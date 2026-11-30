-- Prove2me | solution 1 for PI.SZGW.iNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:20:13.55317+00:00
-- url     : https://prove2.me/submissions/03388877-4e38-4737-af7f-ab38bb162484

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Theorems.hex_d7.hex_35.Thm_PI_BeDiagZp_Asm_ccX
import Theorems.hex_1c.hex_e6.Thm_PI_BeDiagZp_Asm_intX
import Theorems.hex_48.hex_f3.Thm_PI_BeDiagZp_ContPf_cc_C
import Theorems.hex_b4.hex_cc.Thm_PI_BeDiagZp_ContPf_cc_const
import Theorems.hex_68.hex_a2.Thm_PI_BeDiagZp_ContPf_cc_mul
import Theorems.hex_35.hex_27.Thm_PI_BeDiagZp_ContPf_cc_subst
import Theorems.hex_45.hex_66.Thm_PI_BeDiagZp_ContPf_constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
  (hex : PowerSeries.constantCoeff ex = 0) (hlex : PowerSeries.subst ex l = PowerSeries.X)
include hex hlex
namespace PI.SZGW
theorem _root_.solution (hZI : ZpInt) (hZC : ZcFacts) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])) :
    IntegralMv (mulBy l ex (-1) (Xv () : MvPowerSeries Unit ℂ_[p])) := by
  obtain ⟨-, -, -, zNeg, -, -⟩ := hZC p hp2
  have ccU : MvPowerSeries.constantCoeff (Xv () : MvPowerSeries Unit ℂ_[p]) = 0 := ccX ()
  have hlu := constantCoeff_powerSeries_subst_eq_zero_diagonal_padic_substitution _ ccU l (hl0 hex hlex)
  have hMU : CC fun c : ℂ_[p] => mulBy l ex c (Xv () : MvPowerSeries Unit ℂ_[p]) := by
    apply cc_subst ex (fun c => by simp [hlu]) (cc_mul cc_C (cc_const _))
  have H := hZI p Unit _ hMU (fun n => Nint hex hlex hgrp _ ccU (intX ()) n) (-1)
  rw [zNeg] at H
  exact H
end PI.SZGW
