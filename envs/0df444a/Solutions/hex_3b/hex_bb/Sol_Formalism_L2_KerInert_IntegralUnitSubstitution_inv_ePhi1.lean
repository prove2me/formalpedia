-- Prove2me | solution 1 for Formalism.L2.KerInert.IntegralUnitSubstitution.inv_ePhi1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:06:59.068852+00:00
-- url     : https://prove2.me/submissions/b887d7f4-1c86-4a32-a960-915769303497

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_a3.hex_c3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntUnit
import Theorems.hex_f1.hex_aa.Thm_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_pi
import Theorems.hex_a2.hex_c5.Thm_Formalism_L2_KerInert_IntegralUnitSubstitution_cc_expMv
import Theorems.hex_4c.hex_40.Thm_P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_zero__2f19dba9ecf6
import Theorems.hex_dc.hex_9f.Thm_P2M_Formalism_L2_KerInert_IntegralUnitSubstitution_expMv_add___3af28fcb7c53
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_25.hex_b3.Thm_Formalism_MainNotions_Ext_CutA_ph0
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_38.hex_ef.Thm_P2M_PI_FglShared_expMv_subst__fa51dcff15ff
import Theorems.hex_bc.hex_17.Thm_PI_BeDiagZp_ContPf_cc_expMv
import Theorems.hex_91.hex_c9.Thm_PI_FglShared_constantCoeff_logS
import Theorems.hex_e0.hex_8f.Thm_PI_FglShared_expMv_logS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntegralUnitSubstitution
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
variable {p : ℕ} [Fact p.Prime]
variable (g : G1 p)
namespace Formalism.L2.KerInert.IntegralUnitSubstitution
theorem _root_.solution (he1 : PowerSeries.constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1) {σ : Type}
    {y : MvPowerSeries σ ℂ_[p]} (hy : MvPowerSeries.constantCoeff y = 0) :
    (PowerSeries.subst y (ePhi1 g.lam g.abelian₂ g.C g.wq))⁻¹ = Formalism.MainNotions.TaylorLogMetric.expMv (g.phAt y) := by
  set e := ePhi1 g.lam g.abelian₂ g.C g.wq with he
  have hE : PI.FglPhSplit.expMv (PI.FglShared.logS e) = e := PI.FglShared.expMv_logS he1
  have hph : g.ph = -PI.FglShared.logS e := by
    show -logMv e = _
    rfl
  have hl0 : MvPowerSeries.constantCoeff (PI.FglShared.logS e) = 0 := PI.FglShared.constantCoeff_logS e
  have hsy : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero hy
  have hphy0 : MvPowerSeries.constantCoeff (g.phAt y) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hy _ (ph0 g)
  have h1 : PowerSeries.subst y e = Formalism.MainNotions.TaylorLogMetric.expMv (-(g.phAt y)) := by
    conv_lhs => rw [← hE]
    rw [← PI.FglShared.expMv_subst' hy hl0, expMv_pi]
    congr 1
    unfold G1.phAt
    rw [hph, ← PowerSeries.coe_substAlgHom hsy, map_neg, neg_neg]
  have hn0 : MvPowerSeries.constantCoeff (-(g.phAt y)) = 0 := by rw [map_neg, hphy0, neg_zero]
  have hne : MvPowerSeries.constantCoeff (Formalism.MainNotions.TaylorLogMetric.expMv (-(g.phAt y))) ≠ 0 := by
    rw [cc_expMv hn0]; exact one_ne_zero
  rw [h1]
  symm
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hne, ← expMv_add'' hphy0 hn0, add_neg_cancel, expMv_zero']
end Formalism.L2.KerInert.IntegralUnitSubstitution
