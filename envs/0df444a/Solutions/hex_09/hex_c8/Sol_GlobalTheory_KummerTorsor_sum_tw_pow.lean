-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.sum_tw_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:25.801465+00:00
-- url     : https://prove2.me/submissions/7b573b61-6c86-44d0-8e2b-42cd923f3ec6

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_KummerTorsor_geom_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
namespace GlobalTheory.KummerTorsor
theorem _root_.solution (ζ : B) (hζ : ζ ^ (n + 1) = 1)
    (hk : ∀ k : ℕ, 0 < k → k < n + 1 → IsUnit (1 - ζ ^ k)) (j : ℕ) (hj : j < n + 1) :
    ∑ h : Multiplicative (ZMod (n + 1)), tw ζ (-h.toAdd) ^ j = if j = 0 then ((n + 1 : ℕ) : B) else 0 := by
  rw [Fintype.sum_equiv (Multiplicative.toAdd.trans (Equiv.neg (ZMod (n + 1))))
    (fun h => tw ζ (-h.toAdd) ^ j) (fun k => (ζ ^ j) ^ k.val) (fun h => by
      simp only [Equiv.trans_apply, Equiv.neg_apply, tw, ← pow_mul, mul_comm])]
  have : ∑ k : ZMod (n + 1), (ζ ^ j) ^ k.val = ∑ i ∈ Finset.range (n + 1), (ζ ^ j) ^ i := by
    rw [Finset.sum_range]; rfl
  rw [this]
  split_ifs with h0
  · subst h0; simp
  · refine geom_zero (ζ ^ j) ?_ (hk j (Nat.pos_of_ne_zero h0) hj)
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
end GlobalTheory.KummerTorsor
