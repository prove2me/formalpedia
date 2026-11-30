-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.shift_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:26.170856+00:00
-- url     : https://prove2.me/submissions/d45fd584-0eb1-4a5e-96ee-07d708fb6d50

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective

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
theorem _root_.solution {M : Type} [AddCommGroup M] [Module B M] (v w : B) (hvw : w * v = 1)
    (hw : w ^ (n + 1) = 1) (A : ℕ → M) (hA : A (n + 1) = A 0) :
    ∑ j ∈ Finset.range (n + 1), w ^ j • A (j + 1) =
      ∑ j ∈ Finset.range (n + 1), (w ^ j * v) • A j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => (w ^ j * v) • A j), hA]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, mul_assoc, hvw, mul_one]
  · rw [pow_zero, one_mul]
    congr 1
    calc w ^ n = w ^ n * (w * v) := by rw [hvw, mul_one]
      _ = w ^ (n + 1) * v := by ring
      _ = v := by rw [hw, one_mul]
end GlobalTheory.KummerTorsor
