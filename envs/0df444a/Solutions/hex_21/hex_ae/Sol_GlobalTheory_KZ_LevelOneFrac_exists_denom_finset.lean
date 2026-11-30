-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.exists_denom_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:07.170195+00:00
-- url     : https://prove2.me/submissions/8e20fcb8-8703-4d84-bb9d-1fd75d81af31

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_5f.hex_67.Thm_GlobalTheory_KZ_LevelOneFrac_exists_denom
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution (X : Tower Ω ε) (s : Finset X.K) (hs : ∀ c ∈ s, c ∈ IntermediateField.adjoin Ω {X.jK}) :
    ∃ d ∈ Algebra.adjoin Ω {X.jK}, d ≠ 0 ∧ ∀ c ∈ s, d * c ∈ Algebra.adjoin Ω {X.jK} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih (fun c hc => hs c (Finset.mem_insert_of_mem hc))
    obtain ⟨e, he, he0, hea⟩ := exists_denom X (hs a (Finset.mem_insert_self a s))
    refine ⟨e * d, Subalgebra.mul_mem _ he hd, mul_ne_zero he0 hd0, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [mul_comm e d, mul_assoc]
      exact Subalgebra.mul_mem _ hd hea
    · rw [mul_assoc]
      exact Subalgebra.mul_mem _ he (hds c hc)
end GlobalTheory.KZ.LevelOneFrac
