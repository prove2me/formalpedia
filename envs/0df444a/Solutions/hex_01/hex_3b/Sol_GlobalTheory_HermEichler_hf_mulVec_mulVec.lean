-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_mulVec_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:05:40.500467+00:00
-- url     : https://prove2.me/submissions/35ac2afe-c5cf-45da-a406-2744dee99302

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.HermEichler
theorem _root_.solution (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    hf c J (A *ᵥ u) (A *ᵥ v) = hf c (Aᵀ * J * A.map c) u v := by
  have h : (fun i => c ((A *ᵥ v) i)) = A.map c *ᵥ fun i => c (v i) := funext fun i => RingHom.map_mulVec _ _ _ _
  simp only [hf, h, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
end GlobalTheory.HermEichler
