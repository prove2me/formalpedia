-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.phaseOneHorizonBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:00:54.787645+00:00
-- url     : https://prove2.me/submissions/e1a095ef-825d-4a91-97e2-56c2f5732d70

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_5c.hex_e8.Thm_V7_Stage4AboveTwoDualPhase_phaseOnePowerBound
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_b6.hex_1f.Thm_V7_Stage4AboveTwo_hpConstant_pos
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage4AboveTwoDualPhase
private theorem horizon_power_bound {H delta beta rho : ℝ}
    (hH : 0 < H) (hdelta : 0 < delta)
    (_hbeta : 0 < beta) (hrho : 0 < rho) (hprod : beta * rho = 1) :
    let n := Nat.ceil ((H / delta) ^ beta)
    1 ≤ n ∧ H / (n : ℝ) ^ rho ≤ delta := by
  dsimp only
  let x : ℝ := (H / delta) ^ beta
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hH hdelta) _
  have hn : 1 ≤ Nat.ceil x := Nat.ceil_pos.mpr hx
  have hceil : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hnreal : 0 < (Nat.ceil x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hpow := Real.rpow_le_rpow hx.le hceil hrho.le
  have hxpow : x ^ rho = H / delta := by
    dsimp [x]
    rw [← Real.rpow_mul (div_pos hH hdelta).le, hprod, Real.rpow_one]
  rw [hxpow] at hpow
  have hnpow : 0 < (Nat.ceil x : ℝ) ^ rho :=
    Real.rpow_pos_of_pos hnreal _
  constructor
  · exact hn
  · rw [div_le_iff₀ hnpow]
    have := mul_le_mul_of_nonneg_right hpow hdelta.le
    field_simp [hdelta.ne'] at this
    nlinarith
end V7.Stage4AboveTwoDualPhase
namespace V7
end V7
end

set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveHp p / delta) ^ (p / (p + 2))))
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = plateauU p (1 / p) n)
    (hdw : data.dw = plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤ delta := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p + 2 := by linarith
  have hhor := horizon_power_bound
    (Stage4AboveTwo.hpConstant_pos hp) hdelta
    (div_pos hp0 hp2) (div_pos hp2 hp0)
    (by field_simp [hp0.ne', hp2.ne'])
  rw [← hn] at hhor
  have hpower := phaseOnePowerBound p hp n hhor.1 data hass z
    hzstar hznorm hu hdw
  exact le_trans hpower hhor.2
end V7.Stage4AboveTwoDualPhase
