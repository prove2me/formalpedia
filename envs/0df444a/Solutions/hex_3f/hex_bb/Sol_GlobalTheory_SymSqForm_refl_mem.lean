-- Prove2me | solution 1 for GlobalTheory.SymSqForm.refl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:37.836347+00:00
-- url     : https://prove2.me/submissions/37f3db19-e9f2-4bcf-8b42-fc3dbecb8919

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (u : Fin n → ℂ) (c : ℂ) (hu : star u = u) (hc : star c = c)
    (h : c * (c * (u ⬝ᵥ u)) = 2 * c) :
    (1 - c • vecMulVec u u) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hs : star (1 - c • vecMulVec u u) = 1 - c • vecMulVec u u := by
    rw [star_sub, star_one, star_smul, hc, star_eq_conjTranspose, conjTranspose_vecMulVec, hu]
  rw [mem_unitaryGroup_iff, hs]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  rw [h, two_mul, add_smul]
  abel
end GlobalTheory.SymSqForm
