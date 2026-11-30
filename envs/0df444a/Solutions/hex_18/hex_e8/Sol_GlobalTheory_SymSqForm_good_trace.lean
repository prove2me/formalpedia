-- Prove2me | solution 1 for GlobalTheory.SymSqForm.good_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:54.657731+00:00
-- url     : https://prove2.me/submissions/ff2a1b06-f010-4b5d-821b-237ebe459c65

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
theorem _root_.solution : Good (n := n) (fun Z W => (Z * Wᴴ).trace) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a Z Z' W
    simp [add_mul, Matrix.smul_mul, trace_add, trace_smul]
  · intro Z W
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  · intro k Z W _ _
    have hk : k.1ᴴ * k.1 = 1 := by
      have := k.2; rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at this; exact this
    have hct : (k.1ᵀ)ᴴ = (k.1ᴴ)ᵀ := by ext; simp
    have h1 : k.1ᵀ * (k.1ᵀ)ᴴ = 1 := by
      rw [hct, ← transpose_mul, hk, transpose_one]
    show ((k.1 * Z * k.1ᵀ) * (k.1 * W * k.1ᵀ)ᴴ).trace = (Z * Wᴴ).trace
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k.1ᵀ), h1, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, hk, Matrix.mul_one]
end GlobalTheory.SymSqForm
