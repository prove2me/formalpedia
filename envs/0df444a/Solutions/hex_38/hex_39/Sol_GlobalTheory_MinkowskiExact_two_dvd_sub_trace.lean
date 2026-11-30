-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.two_dvd_sub_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:37.331967+00:00
-- url     : https://prove2.me/submissions/1a94f6dd-3eee-4dda-977a-afa26a766c95

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} (h : A ^ 2 ^ k = 1) :
    (2 : ℤ) ∣ n - A.trace := by
  have key : ∀ (k : ℕ) (B : Matrix (Fin n) (Fin n) (ZMod 2)), (B ^ 2 ^ k).trace = B.trace := by
    intro k B
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ZMod.trace_pow_card, ZMod.pow_card, ih]
  have h1 := key k ((Int.castRingHom (ZMod 2)).mapMatrix A)
  rw [← map_pow, h, map_one, Matrix.trace_one, Fintype.card_fin] at h1
  have h2 : (((n : ℤ) - A.trace : ℤ) : ZMod 2) = 0 := by
    push_cast
    rw [h1]
    simp [Matrix.trace]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
end GlobalTheory.MinkowskiExact
