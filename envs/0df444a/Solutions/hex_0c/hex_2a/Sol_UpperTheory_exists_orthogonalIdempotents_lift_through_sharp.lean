-- Prove2me | solution 1 for UpperTheory.exists_orthogonalIdempotents_lift_through_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:05:49.32534+00:00
-- url     : https://prove2.me/submissions/2d075377-3bd3-4487-aafa-ae7bac0b048c

import Definitions.hex_19.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrystallineComparison
import Definitions.hex_b1.hex_d3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFactsAlt
import Definitions.hex_bb.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SplitsOfSplitOn
import Definitions.hex_06.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSecChart
import Definitions.hex_c8.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PPtChart
import Definitions.hex_cc.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PMatchVal
import Definitions.hex_ed.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PSnBasic
import Definitions.hex_01.hex_f9.Def_Development_AutomorphicArithmetic_EtaleIdempotents_ExistsOrthogonalIdempotentsLiftThroughSharp
import Theorems.hex_14.hex_35.Thm_CrystallineSemistableComparison_RL_sharp_cong
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_CompanionTheory_ContFn_complete
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_01.hex_76.Thm_UpperTheory_Ru_crystallineComparison_testFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison UpperTheory.Ru.crystallineComparison UpperTheory.Gal.crystallineComparison
namespace UpperTheory
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (A : Test l) (I : Type) [Fintype I] (e : I → A.obj.U), CompleteOrthogonalIdempotents e →
        ∃ e₀ : I → A.obj.A, CompleteOrthogonalIdempotents e₀ ∧ ∀ i, A.obj.sharp (e₀ i) = e i := by
  intro l _ A I _ e he
  classical
  have hu : ∀ x : A.obj.U, IsIdempotentElem x → ∃! x₀ : A.obj.A, IsIdempotentElem x₀ ∧ A.obj.sharp x₀ = x :=
    (testFacts l A.obj A.property).2.2.2.2
  have s1 : A.obj.sharp 1 = 1 := map_one _
  have hsub : ∀ a : A.obj.A, IsIdempotentElem a → A.obj.sharp (1 - a) = 1 - A.obj.sharp a :=
    (CrystallineSemistableComparison.RL.sharp_cong A.obj).2.2
  have s0 : A.obj.sharp 0 = 0 := by
    have := hsub 1 IsIdempotentElem.one
    simpa [s1] using this
  have h := fun i => (hu (e i) (he.toOrthogonalIdempotents.idem i)).exists
  choose e₀ h1 h2 using h
  have hz : ∀ a : A.obj.A, IsIdempotentElem a → A.obj.sharp a = 0 → a = 0 := fun a ha hs =>
    (hu 0 IsIdempotentElem.zero).unique ⟨ha, hs⟩ ⟨IsIdempotentElem.zero, s0⟩
  have hort : ∀ i j, i ≠ j → e₀ i * e₀ j = 0 := fun i j hij =>
    hz _ ((h1 i).mul (h1 j)) (by
      rw [map_mul, h2, h2]
      exact he.toOrthogonalIdempotents.ortho hij)
  have hoi : OrthogonalIdempotents e₀ := ⟨h1, fun i j hij => hort i j hij⟩

  have hprod : ∀ s : Finset I, IsIdempotentElem (1 - ∑ i ∈ s, e₀ i) ∧
      ∀ i ∈ s, (1 - ∑ k ∈ s, e₀ k) * e₀ i = 0 := by
    intro s
    have hmul : ∀ i ∈ s, (∑ k ∈ s, e₀ k) * e₀ i = e₀ i := by
      intro i hi
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi
        (fun k _ hk => hort k i hk)]
      exact h1 i
    have hsq : (∑ k ∈ s, e₀ k) * (∑ k ∈ s, e₀ k) = ∑ k ∈ s, e₀ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hmul
    refine ⟨?_, fun i hi => ?_⟩
    · change (1 - ∑ k ∈ s, e₀ k) * (1 - ∑ k ∈ s, e₀ k) = _
      linear_combination hsq
    · rw [sub_mul, one_mul, hmul i hi, sub_self]
  obtain ⟨t1, t2⟩ := hprod Finset.univ
  have ht : A.obj.sharp (1 - ∑ i, e₀ i) = 0 := by
    have hk : ∀ i, A.obj.sharp (1 - ∑ k, e₀ k) * e i = 0 := fun i => by
      rw [← h2 i, ← map_mul, t2 i (Finset.mem_univ i), s0]
    calc A.obj.sharp (1 - ∑ k, e₀ k) = A.obj.sharp (1 - ∑ k, e₀ k) * ∑ i, e i := by
          rw [he.complete, mul_one]
      _ = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun i _ => hk i
  have hsum : ∑ i, e₀ i = 1 := by
    have := hz _ t1 ht
    linear_combination -this
  exact ⟨e₀, ⟨hoi, hsum⟩, h2⟩
end UpperTheory
