-- Prove2me | solution 1 for Formalism.L2.KerInert.WeierstrassScaling.rescale_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:03.055544+00:00
-- url     : https://prove2.me/submissions/40cdeff6-08c4-4dc7-aa11-0619803f6512

import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e5.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ExistsWittSeriesInverseFormalGroupIso
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDict
import Theorems.hex_2c.hex_0e.Thm_P2M_Formalism_L2_KerInert_WeierstrassScaling_rescale_C__4f802c3acca9
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_d7.Thm_P2M_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_rescale_C__9e9413c179be
import Theorems.hex_1b.hex_bd.Thm_P2M_Formalism_L2_Th1_A_WpSh_rescale_C__e9f3bb5ac876
import Theorems.hex_37.hex_6c.Thm_P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WeierstrassScaling
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.KerInert.ParameterChangeLemmas Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
variable (ν : ℂ_[p]) (hν : ν ≠ 0)
namespace Formalism.L2.KerInert.WeierstrassScaling
theorem _root_.solution (c a : ℂ_[p]) :
    PowerSeries.rescale c (algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a) = algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a := by
  rw [PowerSeries.algebraMap_eq]; exact rescale_C' c a
end Formalism.L2.KerInert.WeierstrassScaling
