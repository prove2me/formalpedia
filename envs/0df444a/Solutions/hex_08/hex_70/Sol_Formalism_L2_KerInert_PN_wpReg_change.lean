-- Prove2me | solution 1 for Formalism.L2.KerInert.PN.wpReg_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:00:28.151498+00:00
-- url     : https://prove2.me/submissions/fbc921f8-1367-425c-aad7-877b1669a3f3

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_d0.hex_a6.Thm_P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b
import Theorems.hex_dd.hex_f4.Thm_Formalism_L2_KerInert_Sigma_wpReg_eq
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_27.hex_7d.Thm_Formalism_L2_Th1_F_seriesScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
variable {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K)
namespace Formalism.L2.KerInert.PN
theorem _root_.solution : Formalism.L2.Th1.A.wpReg (C • W) =
    PowerSeries.C (((C.u⁻¹ : Kˣ) : K) ^ 2) * PowerSeries.rescale ((C.u⁻¹ : Kˣ) : K) (Formalism.L2.Th1.A.wpReg W) := by
  rw [Formalism.L2.KerInert.Sigma.wpReg_eq, Formalism.L2.KerInert.Sigma.wpReg_eq, (g_change' W C).1, (g_change' W C).2]
  exact (Formalism.L2.Th1.F.seriesScale K _ _ _).2.2.2.1
end Formalism.L2.KerInert.PN
