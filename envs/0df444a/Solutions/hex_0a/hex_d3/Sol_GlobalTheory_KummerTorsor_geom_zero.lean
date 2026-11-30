-- Prove2me | solution 1 for GlobalTheory.KummerTorsor.geom_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:04.540488+00:00
-- url     : https://prove2.me/submissions/9f841642-f358-4461-bc63-7091a6d9533a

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
theorem _root_.solution (z : B) (hz : z ^ (n + 1) = 1) (hu : IsUnit (1 - z)) :
    ∑ i ∈ Finset.range (n + 1), z ^ i = 0 := by
  have h := geom_sum_mul z (n + 1)
  rw [hz, sub_self] at h
  have hu' : IsUnit (z - 1) := by rw [← neg_sub]; exact hu.neg
  exact hu'.mul_left_eq_zero.1 h
end GlobalTheory.KummerTorsor
