-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.hasSubst_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:07:40.519486+00:00
-- url     : https://prove2.me/submissions/628d7855-9536-413f-9e29-d302e6dea85a

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_6d.hex_a5.Thm_Formalism_L2_KerInert_K1_cc_logX
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution {ι : Type} [Finite ι] :
    MvPowerSeries.HasSubst (fun i : ι => PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries ι (K0 p)) (logF p)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero cc_logX
end Formalism.L2.KerInert.K1
