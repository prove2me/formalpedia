-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.uniform_transport_piece_laws
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T17:06:17.842158+00:00
-- url     : https://prove2.me/submissions/8b6ca06f-e3aa-4dca-a7bf-4ac102646027

import Theorems.hex_b2.hex_1b.Thm_Kyprianou_Ch10_Levy_quantile_transport
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped Topology NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.solution
    {μ : ℕ → Measure (ℝ × ℝ)} (hμ : ∀ k, IsProbabilityMeasure (μ k))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {U : ℕ → Ω₀ → ℝ}
    (hUmeas : ∀ n, Measurable (U n))
    (hUindep : ProbabilityTheory.iIndepFun U P)
    (hUlaw : ∀ n, ProbabilityTheory.HasLaw (U n)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hUN : ProbabilityTheory.Indep
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
      (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
        MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k n, Measurable (X k n)) ∧
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ => X p.1 p.2) P ∧
      (∀ k n, ProbabilityTheory.HasLaw (X k n) (μ k) P) ∧
      ProbabilityTheory.Indep
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (X p.1 p.2) inferInstance)
        (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
          MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by
  classical
  -- Borel isomorphism `ℝ × ℝ ≃ᵐ ℝ` (Borel Isomorphism Theorem).
  have hnc1 : ¬ Countable (ℝ × ℝ) := by
    have h : Uncountable (ℝ × ℝ) :=
      (show Function.Injective (fun t : ℝ => (t, (0 : ℝ))) from
        fun a b h => congrArg Prod.fst h).uncountable
    exact h.not_countable
  have hnc2 : ¬ Countable ℝ := (inferInstance : Uncountable ℝ).not_countable
  set e : ℝ × ℝ ≃ᵐ ℝ :=
    PolishSpace.measurableEquivOfNotCountable hnc1 hnc2 with he_def
  -- Quantile transport for each pushforward law `(μ k).map e` (Q1).
  have hQ : ∀ k, ∃ Q : ℝ → ℝ, Measurable Q ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = (μ k).map e := by
    intro k
    haveI : IsProbabilityMeasure ((μ k).map e) :=
      MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    exact Kyprianou.Ch10.Levy.quantile_transport ((μ k).map e)
  choose Q hQmeas hQmap using hQ
  -- The transport functions `f k = e.symm ∘ Q k`.
  set f : ℕ → ℝ → ℝ × ℝ := fun k => e.symm ∘ Q k with hfdef
  have hfmeas : ∀ k, Measurable (f k) := fun k =>
    e.symm.measurable.comp (hQmeas k)
  refine ⟨fun k n => f k ∘ U (Nat.pair k n), ?_, ?_, ?_, ?_⟩
  · intro k n
    exact (hfmeas k).comp (hUmeas _)
  · -- Joint independence: pair reindexing, then per-pair transport.
    have hpairinj : Function.Injective (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
      intro p q h
      have h2 := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at h2
      exact Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
    have hZ' : ProbabilityTheory.iIndepFun
        (fun p : ℕ × ℕ => U (Nat.pair p.1 p.2)) P :=
      hUindep.precomp hpairinj
    exact hZ'.comp (fun p => f p.1) (fun p => hfmeas p.1)
  · intro k n
    refine ⟨((hfmeas k).comp (hUmeas _)).aemeasurable, ?_⟩
    have h1 : P.map (f k ∘ U (Nat.pair k n))
        = (P.map (U (Nat.pair k n))).map (f k) :=
      (MeasureTheory.Measure.map_map (hfmeas k) (hUmeas _)).symm
    rw [h1, (hUlaw _).map_eq]
    have h2 : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (f k)
        = ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (Q k)).map e.symm :=
      (MeasureTheory.Measure.map_map e.symm.measurable (hQmeas k)).symm
    rw [h2, hQmap k]
    have hee : e.symm ∘ e = id := funext fun x => e.symm_apply_apply x
    rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable, hee,
      MeasureTheory.Measure.map_id]
  · -- Independence from `N`: each transported σ-algebra sits under `σ(U)`.
    have hle : (⨆ p : ℕ × ℕ,
          MeasurableSpace.comap (f p.1 ∘ U (Nat.pair p.1 p.2)) inferInstance) ≤
        (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) := by
      apply iSup_le
      intro p
      exact le_trans
        (MeasurableSpace.comap_le_comap_of_eq_comp (f p.1) (hfmeas p.1)
          (rfl : (f p.1 ∘ U (Nat.pair p.1 p.2)) = f p.1 ∘ U (Nat.pair p.1 p.2)))
        (le_iSup (fun n => MeasurableSpace.comap (U n) inferInstance)
          (Nat.pair p.1 p.2))
    exact ProbabilityTheory.indep_of_indep_of_le hUN hle le_rfl

end Levy
end Ch10
end Kyprianou
