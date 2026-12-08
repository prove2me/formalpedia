-- Prove2me | solution 1 for Formalism.L2.KerInert.IntegralUnitSubstitution.expMv_subst_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T05:40:52.984817+00:00
-- url     : https://prove2.me/submissions/0c15d885-407e-4a48-9e45-0a7a6e4f296c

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
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_fc.hex_ce.Thm_PI_FglPhSplit_Wk_expMv_eq_subst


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
namespace Formalism.L2.KerInert.IntegralUnitSubstitution
theorem _root_.solution {σ : Type} {F : MvPowerSeries σ ℂ_[p]} (hF : MvPowerSeries.constantCoeff F = 0) :
    Formalism.MainNotions.TaylorLogMetric.expMv F = PowerSeries.subst F (PowerSeries.exp ℂ_[p]) := by
  rw [expMv_pi]; exact PI.FglPhSplit.Wk.expMv_eq_subst hF
end Formalism.L2.KerInert.IntegralUnitSubstitution
