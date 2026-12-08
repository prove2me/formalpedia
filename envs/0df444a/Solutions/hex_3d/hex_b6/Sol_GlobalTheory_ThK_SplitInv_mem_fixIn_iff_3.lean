-- Prove2me | solution 3 for GlobalTheory.ThK.SplitInv.mem_fixIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:34.25402+00:00
-- url     : https://prove2.me/submissions/a5c3d91a-4c9f-4c60-8ff9-1d37fb2e5186

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
theorem solution {H : Type} [Group H] (S : Submodule ℂ (H → ℂ)) (K : Subgroup H) (φ : H → ℂ) :
    φ ∈ fixIn S K ↔ φ ∈ S ∧ ∀ k ∈ K, rt k φ = φ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixIn; first | tauto | simp_all | grind | aesop)
