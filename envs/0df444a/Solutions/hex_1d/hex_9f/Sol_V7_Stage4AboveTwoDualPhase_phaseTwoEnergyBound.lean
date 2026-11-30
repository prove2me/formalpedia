-- Prove2me | solution 1 for V7.Stage4AboveTwoDualPhase.phaseTwoEnergyBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:21:48.56636+00:00
-- url     : https://prove2.me/submissions/8bd336b5-e884-4b86-a24a-a0725bd81550

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_6b.hex_d5.Thm_V7_Stage4AboveTwo_conjugate_pos
import Theorems.hex_da.hex_7b.Thm_V7_Stage4AboveTwo_growthConstant_pos
import Theorems.hex_99.hex_45.Thm_V7_aboveDualTerminalEnergy
import Theorems.hex_14.hex_4c.Thm_V7_aboveWeightErrorBalance


set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase
namespace V7.Stage4AboveTwoDualPhase
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (delta : ℝ) (hdelta : 0 < delta)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      delta /
        (aboveGrowthConstant p *
          (delta ^ (conjugateExponent p) / conjugateExponent p) ^
            (aboveBudgetExponent p) *
          (n : ℝ) ^ ((p + 2) / p)) +
      (delta ^ (conjugateExponent p) / conjugateExponent p) / 2 := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < conjugateExponent p := Stage4AboveTwo.conjugate_pos hp
  let eta := delta ^ (conjugateExponent p) / conjugateExponent p
  have heta : 0 < eta := div_pos (Real.rpow_pos_of_pos hdelta _) hq
  have hbal := V7.aboveWeightErrorBalance p hp n hn eta heta
  change
    aboveErrorSum p n (plateauU p eta n) (plateauDw p eta n) ≤ eta / 2 ∧
      plateauU p eta n n =
        aboveGrowthConstant p * eta ^ aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p) at hbal
  have hdual := V7.aboveDualTerminalEnergy p hp n data hass
  rw [hu, hdw] at hdual
  have hden : 0 < plateauU p eta n n := by
    rw [hbal.2]
    have hc := Stage4AboveTwo.growthConstant_pos hp
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    positivity
  have hfirst :
      (data.oracle.value (data.q 0) - sInf (Set.range data.oracle.value)) /
          plateauU p eta n n ≤ delta / plateauU p eta n n :=
    div_le_div_of_nonneg_right hgap0 hden.le
  have hsum := add_le_add hfirst hbal.1
  calc
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
        (data.oracle.value (data.q 0) - sInf (Set.range data.oracle.value)) /
            plateauU p eta n n +
          aboveErrorSum p n (plateauU p eta n) (plateauDw p eta n) := hdual
    _ ≤ delta / plateauU p eta n n + eta / 2 := hsum
    _ = delta /
          (aboveGrowthConstant p * eta ^ aboveBudgetExponent p *
            (n : ℝ) ^ ((p + 2) / p)) + eta / 2 := by rw [hbal.2]
    _ = _ := by rfl
end V7.Stage4AboveTwoDualPhase
