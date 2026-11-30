-- Prove2me | solution 1 for GlobalTheory.Forms.torsion_eq_bot_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:05:39.896425+00:00
-- url     : https://prove2.me/submissions/21273e80-287b-41b8-8e9c-92b1b6bf5c16

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable (O : Type*) [CommRing O] (X : Type*) [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution [IsDomain O] [Module.Finite ℤ O]
    [Module.IsTorsionFree ℤ X] : Submodule.torsion O X = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨a, ha⟩, hx⟩
  obtain ⟨n, hn, c, hc⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd ha
  have h : n • x = 0 := by
    have hx' : a • x = 0 := hx
    rw [← Int.cast_smul_eq_zsmul O, ← eq_intCast (algebraMap ℤ O), hc, mul_comm, mul_smul, hx',
      smul_zero]
  exact (smul_eq_zero.1 h).resolve_left hn
end GlobalTheory.Forms
