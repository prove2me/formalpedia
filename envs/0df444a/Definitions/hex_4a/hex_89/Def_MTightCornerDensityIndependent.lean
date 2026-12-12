-- Prove2me | Definitions.hex_4a.hex_89.Def_MTightCornerDensityIndependent
-- name    : MTightCornerDensityIndependent
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:21:06.480648+00:00
-- url     : https://prove2.me/theorems/4a89302c-eb55-52ec-b44c-17d3393cb4eb
-- title:
--   Matroid prophet module Submission.TightCorner.DensityIndependent
-- statement:
--   Module `Submission.TightCorner.DensityIndependent` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/DensityIndependent.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_f4.hex_54.Def_MTightCornerGeneratorExtension
import Definitions.hex_a9.hex_73.Def_MTightCornerGeneratorRetention
import Definitions.hex_cc.hex_69.Def_MOAIProbabilityMatroidProphetDensityBasic

/-!
Independent-basis form of the density-expansion generator step. This strengthens the source's
closure-only generators so each density insertion can be tested against a greedy prefix.
-/

namespace TightCorner

open Set OAI.MatroidProphet

/-- The density expansion can be generated from a basis of the prior flat by an independent
extension. The extension cost obeys the original density resource inequality. -/
theorem densityExpansion_independent_generator_step
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D P R : Set α) (hR : M.IsFlat R)
    (hPR : P ⊆ R) (hRQ : R ⊆ densityExpansion M hE κ D P) :
    ∃ B K : Set α,
      M.IsBasis B R ∧ K ⊆ (D ∩ densityExpansion M hE κ D P) \ M.closure R ∧
      M.Indep (B ∪ K) ∧ M.closure (B ∪ K) = densityExpansion M hE κ D P ∧
      κ * K.ncard + (D ∩ R).ncard ≤
        (D ∩ densityExpansion M hE κ D P).ncard := by
  classical
  let Q := densityExpansion M hE κ D P
  have hQ : IsDensityMax M κ D P Q := (densityExpansion_spec M hE κ D P).1
  have hgen : M.closure (R ∪ (D ∩ Q)) = Q := by
    apply Subset.antisymm
    · exact (M.closure_subset_closure (union_subset hRQ inter_subset_right)).trans_eq hQ.1.closure
    · calc
        Q = M.closure (P ∪ (D ∩ Q)) := (densityExpansion_generated M hE κ hκ D P).symm
        _ ⊆ M.closure (R ∪ (D ∩ Q)) :=
          M.closure_subset_closure (union_subset_union hPR Subset.rfl)
  obtain ⟨B, K, hB, hK, hInd, hSpan, hCard⟩ :=
    exists_independent_closure_witness M hE R (D ∩ Q)
  have hSpanQ : M.closure (B ∪ K) = Q := by
    rw [hSpan, hgen]
  have hnat : natRank M (R ∪ (D ∩ Q)) = natRank M Q := by
    have h := congrArg (natRank M) hgen
    rw [natRank_closure] at h
    exact h
  have hcond : conditionalRank M (D ∩ Q) R + natRank M R = natRank M Q := by
    calc
      conditionalRank M (D ∩ Q) R + natRank M R = natRank M ((D ∩ Q) ∪ R) :=
        conditionalRank_add_base M (D ∩ Q) R
      _ = natRank M (R ∪ (D ∩ Q)) := by rw [union_comm]
      _ = natRank M Q := hnat
  have hCardQ : K.ncard + natRank M R = natRank M Q := by
    rw [hCard]
    exact hcond
  have hm := hQ.2.2 R hR hPR
  dsimp [densityObjective] at hm
  have hmul := congrArg (fun x : ℕ => κ * x) hCardQ
  rw [Nat.mul_add] at hmul
  have hcost : κ * K.ncard + (D ∩ R).ncard ≤ (D ∩ Q).ncard := by
    exact_mod_cast (show (κ : ℤ) * K.ncard + (D ∩ R).ncard ≤ (D ∩ Q).ncard by
      have hmul' : (κ : ℤ) * K.ncard + (κ : ℤ) * natRank M R =
          (κ : ℤ) * natRank M Q := by exact_mod_cast hmul
      omega)
  refine ⟨B, K, hB, ?_, hInd, ?_, ?_⟩
  · intro e he
    refine ⟨(hK he).1, ?_⟩
    intro heR
    have heB : e ∈ M.closure B := by simpa [hB.closure_eq_closure] using heR
    have heBK : e ∈ B ∪ K := Or.inr he
    have hnot := hInd.notMem_closure_sdiff_of_mem (e := e) heBK
    have hnotB : e ∉ B := by
      intro hx
      exact (hK he).2 (M.subset_closure R hR.subset_ground (hB.subset hx))
    have hsub : B ⊆ (B ∪ K) \ {e} := by
      intro x hx
      refine ⟨Or.inl hx, ?_⟩
      rintro rfl
      exact hnotB hx
    exact hnot (M.closure_mono hsub heB)
  · exact hSpanQ
  · simpa [Q] using hcost

/-- The generator batch from the density step is retained occurrence-by-occurrence whenever
its preceding actual stream labels are already spanned by the preceding flat. -/
theorem densityExpansion_generators_retained
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D P R : Set α) (hR : M.IsFlat R) (hPR : P ⊆ R)
    (hRQ : R ⊆ densityExpansion M hE κ D P)
    (label : β → α) (time : β → ℕ) :
    ∃ B K : Set α,
      M.IsBasis B R ∧ K ⊆ (D ∩ densityExpansion M hE κ D P) \
        M.closure R ∧ M.Indep (B ∪ K) ∧
      M.closure (B ∪ K) = densityExpansion M hE κ D P ∧
      κ * K.ncard + (D ∩ R).ncard ≤
        (D ∩ densityExpansion M hE κ D P).ncard ∧
      (∀ o, label o ∈ K →
        (∀ p, time p < time o → label p ∈ M.closure R) →
        o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time) := by
  obtain ⟨B, K, hB, hK, hInd, hSpan, hCost⟩ :=
    densityExpansion_independent_generator_step M hE κ hκ D P R hR hPR hRQ
  refine ⟨B, K, hB, hK, hInd, hSpan, hCost, ?_⟩
  intro o ho hprior
  exact retained_of_outside_set_closure M label time o R hprior
    (fun hx => (hK ho).2 hx)

end TightCorner


