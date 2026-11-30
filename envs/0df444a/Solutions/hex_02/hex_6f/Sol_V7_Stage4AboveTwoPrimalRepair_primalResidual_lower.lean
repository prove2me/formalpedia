-- Prove2me | solution 1 for V7.Stage4AboveTwoPrimalRepair.primalResidual_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:11.340265+00:00
-- url     : https://prove2.me/submissions/ddf192bc-5ff9-4c01-9666-1a3ec3cef60f

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_21.hex_6c.Thm_V7_Stage4AboveTwo_aboveMixedResidual_lower
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage4AboveTwoPrimalRepair
private lemma weight_pos_on_horizon (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k ≤ n, 0 < u k := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  by_cases hk0 : k = 0
  · simpa [hk0] using hu0
  by_cases hkn : k < n
  · exact (hweights k hkn).1
  · have hkeq : k = n := by omega
    rw [hkeq, hun]
    exact (hweights (n - 1) (by omega)).1
private lemma increment_nonneg (n : ℕ) (u dw : ScalarSeq)
    (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b) :
    ∀ k < n, 0 ≤ dw k := by
  rcases hcoeff with
    ⟨hu0, hun, hdwn, hc00, hb00, hweights, hcstep, hrows, hsupp, hbrows⟩
  intro k hk
  rw [(hweights k hk).2.2.1]
  by_cases hk0 : k = 0
  · simp [hk0, hu0.le]
  · simp only [hk0, ↓reduceIte]
    apply sub_nonneg.mpr
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    simpa [Nat.sub_add_cancel hk1] using (hweights (k - 1) (by omega)).2.1
end V7.Stage4AboveTwoPrimalRepair
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoPrimalRepair
namespace V7.Stage4AboveTwoPrimalRepair
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AbovePrimalPhaseData p d n)
    (hcoeff : AboveCoefficientAssumptions n data.u data.dw
      data.alpha data.c data.b) :
    primalResidual p n data ≥ -aboveErrorSum p n data.u data.dw := by
  have hbase := Stage4AboveTwo.aboveMixedResidual_lower p hp n data.u data.dw
    (fun k => data.oracle.gradient (data.x k)) (fun k => -data.v k)
    (fun k hk => weight_pos_on_horizon n data.u data.dw data.alpha data.c data.b
      hcoeff k (by omega))
    (increment_nonneg n data.u data.dw data.alpha data.c data.b hcoeff)
  have heq : Stage4AboveTwo.aboveMixedResidual p n data.u data.dw
      (fun k => data.oracle.gradient (data.x k)) (fun k => -data.v k) =
      primalResidual p n data := by
    unfold Stage4AboveTwo.aboveMixedResidual primalResidual
    apply Finset.sum_congr rfl
    intro k hk
    have hv : -data.v k - -data.v (k + 1) = data.v (k + 1) - data.v k := by
      abel
    rw [hv]
  rw [heq] at hbase
  exact hbase
end V7.Stage4AboveTwoPrimalRepair
