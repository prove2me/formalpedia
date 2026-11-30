-- Prove2me | solution 1 for FoundationsRL.E2DStructured.e2d_confidence_regret_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:31.79457+00:00
-- url     : https://prove2.me/submissions/e1d0a848-255e-49cd-b2bc-8a77f079879b

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_73.hex_5d.Def_FoundationsRL_E2DStructured_HasFiniteGame
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Definitions.hex_a7.hex_07.Def_FoundationsRL_E2DStructured_decSup
import Definitions.hex_0b.hex_f3.Def_FoundationsRL_E2DStructured_IsE2DChoice
import Definitions.hex_13.hex_6d.Def_FoundationsRL_E2DStructured_regret
import Definitions.hex_ae.hex_44.Def_FoundationsRL_E2DStructured_OnlineRegressionGuarantee
import Definitions.hex_35.hex_58.Def_FoundationsRL_E2DStructured_confidenceSet
import Theorems.hex_83.hex_6e.Thm_FoundationsRL_E2DStructured_ereal_sum_bound
import Theorems.hex_38.hex_af.Thm_FoundationsRL_E2DStructured_dec_hull_eq_dec_sup

open MeasureTheory
open scoped ENNReal
open FoundationsRL.E2DStructured

theorem solution {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Set (D → ℝ)) (hF : IsRewardClass F)
    (fstar : D → ℝ) (hfstar : fstar ∈ F) (γ : ℝ) (hγ : 0 < γ) (T : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (est : ℝ)
    (p : ℕ → Ω → ProbabilityMeasure D) (fhat : ℕ → Ω → D → ℝ)
    (hfhat : ∀ t < T, ∀ ω, Measurable (fhat t ω))
    (hE2D : ∀ t < T, ∀ ω, IsE2DChoice γ
      (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) (fhat t ω) (p t ω))
    (horacle : OnlineRegressionGuarantee P T δ est p fhat fstar) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        ∑ t ∈ Finset.range T,
          decSup γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) +
          (γ : EReal) * (est : EReal)} ∧
    (HasFiniteGame F → ENNReal.ofReal (1 - δ) ≤ P {ω | ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        ∑ t ∈ Finset.range T,
          decHull γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) +
          (γ : EReal) * (est : EReal)}) := by
  -- on the oracle event, fstar lies in every confidence set
  have hmem : ∀ ω, ((cumSqError T (fun t => p t ω) (fun t => fhat t ω) fstar : ℝ≥0∞) : EReal)
      ≤ (est : EReal) → ∀ t ≤ T,
      fstar ∈ confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω) := by
    intro ω hω t ht
    refine ⟨hfstar, le_trans ?_ hω⟩
    apply EReal.coe_ennreal_le_coe_ennreal_iff.2
    unfold cumSqError
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ht)
  have hpt : ∀ ω, ((cumSqError T (fun t => p t ω) (fun t => fhat t ω) fstar : ℝ≥0∞) : EReal)
      ≤ (est : EReal) → ((regret T fstar (fun t => p t ω) : ℝ≥0∞) : EReal) ≤
        ∑ t ∈ Finset.range T,
          decSup γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) +
          (γ : EReal) * (est : EReal) := by
    intro ω hω
    have key := ereal_sum_bound T γ hγ.le (fun t => expectedGap fstar (p t ω))
      (fun t => sqError (p t ω) (fhat t ω) fstar)
      (fun t => decSup γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω))) est ?_ hω
    · unfold regret
      exact key
    · intro t ht
      have hsym : sqError (p t ω) (fhat t ω) fstar = sqError (p t ω) fstar (fhat t ω) := by
        unfold sqError
        congr 1
        funext x
        rw [sub_sq_comm]
      have hm := hmem ω hω t ht.le
      have h1 : decObjective γ fstar (fhat t ω) (p t ω) ≤
          decGame γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) (fhat t ω) (p t ω) :=
        le_iSup₂ (f := fun f (_ : f ∈ confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) =>
          decObjective γ f (fhat t ω) (p t ω)) fstar hm
      have h2 : dec γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) (fhat t ω) ≤
          decSup γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) :=
        le_iSup₂ (f := fun (g : D → ℝ) (_ : Measurable g) =>
          dec γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) g)
          (fhat t ω) (hfhat t ht ω)
      have h3 := hE2D t ht ω
      unfold IsE2DChoice at h3
      unfold decObjective at h1
      rw [hsym]
      exact h1.trans (h3.trans h2)
  refine ⟨le_trans horacle (measure_mono fun ω hω => hpt ω hω), fun hfin =>
    le_trans horacle (measure_mono fun ω hev => ?_)⟩
  simp only [Set.mem_setOf_eq] at hev ⊢
  have hsum : ∑ t ∈ Finset.range T,
        decSup γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) =
      ∑ t ∈ Finset.range T,
        decHull γ (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsub : confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω) ⊆ F :=
      fun f hf => hf.1
    have hRC : IsRewardClass (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) :=
      fun f hf => hF f (hsub hf)
    have hFG : HasFiniteGame (confidenceSet F est t (fun i => p i ω) (fun i => fhat i ω)) := by
      rcases hfin with hD | ⟨hFf, hb⟩
      · exact Or.inl hD
      · exact Or.inr ⟨hFf.subset hsub, fun f hf => hb f (hsub hf)⟩
    exact dec_hull_eq_dec_sup _ hRC
      ⟨fstar, hmem ω hev t (Finset.mem_range.1 ht).le⟩ hFG γ hγ
  rw [← hsum]
  exact hpt ω hev
