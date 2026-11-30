-- Prove2me | solution 1 for GlobalTheory.LemY.coeff_add_p_pow_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:30.506618+00:00
-- url     : https://prove2.me/submissions/b25830dc-8674-447b-af21-d48425253ddd

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] [CharP K p] (n k : ℕ)
    (hk : k < n) (a y : WittVector p K) : (a + (p : WittVector p K) ^ n * y).coeff k = a.coeff k := by
  have h := (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero (x := a + (p : WittVector p K) ^ n * y)
    (y := a) (n := n)).2 (fun m hm => by
      rw [add_sub_cancel_left, mul_comm]
      exact WittVector.mul_pow_charP_coeff_zero _ hm)
  exact h k hk
end GlobalTheory.LemY
