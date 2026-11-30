-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.FglPtW.linGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:41.104989+00:00
-- url     : https://prove2.me/submissions/acdd1da3-d84a-466a-a89b-6dd6238633d5

import Definitions.hex_43.hex_88.Def_Formalism_PeriodIntegrals_FglPtW
import Definitions.hex_d8.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupPoints_ConstantCoeffLogEqZero
import Theorems.hex_e3.hex_87.Thm_PI_UnitaryGroupMassFormula_FglPtW_constantCoeff_log_eq_zero
import Theorems.hex_c8.hex_6e.Thm_PI_UnitaryGroupMassFormula_FglPtW_log_exp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FglPtW
open PI.FglPtW
namespace PI.UnitaryGroupMassFormula.FglPtW
theorem _root_.solution (hA : AddGen) (hM : MulGen) : LinGen := by
  intro K _ S l ex h0 hlex hF ι _ c hc σ a ha
  classical
  have hl0 := constantCoeff_log_eq_zero h0 hlex
  have cc : ∀ y : MvPowerSeries σ K, MvPowerSeries.constantCoeff y = 0 →
      MvPowerSeries.constantCoeff (PowerSeries.subst y l) = 0 :=
    fun y hy => PowerSeries.constantCoeff_subst_eq_zero hy l hl0
  have csum : ∀ s : Finset ι, MvPowerSeries.constantCoeff
      (∑ j ∈ s, MvPowerSeries.C (c j) * PowerSeries.subst (a j) l) = 0 := by
    intro s
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, cc _ (ha j).2, mul_zero]
  suffices H : ∀ s : Finset ι, PtOver S (PowerSeries.subst
      (∑ j ∈ s, MvPowerSeries.C (c j) * PowerSeries.subst (a j) l) ex) from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, PowerSeries.subst_zero_of_constantCoeff_zero h0]
    exact ⟨fun n => by simp [S.zero_mem], by simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hx : MvPowerSeries.constantCoeff
        (MvPowerSeries.C (c j) * PowerSeries.subst (a j) l) = 0 := by
      rw [map_mul, cc _ (ha j).2, mul_zero]
    have key : PowerSeries.subst (MvPowerSeries.C (c j) * PowerSeries.subst (a j) l +
          ∑ i ∈ s, MvPowerSeries.C (c i) * PowerSeries.subst (a i) l) ex =
        PowerSeries.subst
          (PowerSeries.subst (PowerSeries.subst
            (MvPowerSeries.C (c j) * PowerSeries.subst (a j) l) ex) l +
           PowerSeries.subst (PowerSeries.subst
            (∑ i ∈ s, MvPowerSeries.C (c i) * PowerSeries.subst (a i) l) ex) l) ex := by
      rw [log_exp_eq h0 hlex _ hx, log_exp_eq h0 hlex _ (csum s)]
    rw [key]
    exact hA K S l ex h0 hlex hF σ _ _ (hM K S l ex h0 hlex (c j) (hc j) σ (a j) (ha j)) ih
end PI.UnitaryGroupMassFormula.FglPtW
