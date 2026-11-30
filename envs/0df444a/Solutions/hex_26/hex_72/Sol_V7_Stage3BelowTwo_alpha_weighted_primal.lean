-- Prove2me | solution 1 for V7.Stage3BelowTwo.alpha_weighted_primal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:53:22.506546+00:00
-- url     : https://prove2.me/submissions/bdb91380-60df-403c-a216-ef1c821c3b06

import Definitions.hex_8a.hex_c9.Def_V7_Proofs_Stage3BelowTwo_Primal
import Definitions.hex_e9.hex_af.Def_V7_Proofs_Stage3BelowTwo_Identity
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwo
namespace V7.Stage3BelowTwo
theorem _root_.solution (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : BelowCoefficientAssumptions n u dw alpha c b)
    (A : VectorSeq d) (k : ℕ) (hk : k < n) :
    weightedSum (k + 1) (alpha (k + 1)) A = dw k • A k := by
  have halpha := (hcoeff.2.2.2.2.2.1 k hk).2.2
  ext j
  simp only [weightedSum, Pi.smul_apply]
  rw [Finset.sum_eq_single k]
  · rw [halpha k]
    simp
  · intro i hi hik
    rw [halpha i]
    simp [hik]
  · simp
end V7.Stage3BelowTwo
