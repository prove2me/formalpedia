-- Prove2me | solution 1 for Formalism.L2.Th1.D.BiextensionAlongSeries.simeq_serAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:10:21.93356+00:00
-- url     : https://prove2.me/submissions/45b2c707-2993-4870-9c9a-f00a4337937d

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_70.hex_7e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_RelativeThetaFactorization
import Definitions.hex_2e.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionOfExpSpec
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionPointsOfExpSpec
import Definitions.hex_5f.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_BiextensionRelationOfExpSpec
import Theorems.hex_ab.hex_f8.Thm_Formalism_FG_FormalGroupCoefficients_integral_X
import Theorems.hex_87.hex_49.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLawNegation_integral_X
import Theorems.hex_43.hex_1f.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_integral_X
import Theorems.hex_67.hex_93.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_integral_X
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_4f.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_X
import Theorems.hex_10.hex_9a.Thm_Formalism_InvariantFactorPaths_G7_mvExp_add
import Theorems.hex_25.hex_f8.Thm_Formalism_L2_Th1_D_FormalExponential_integral_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp torus entLog bSum linSub idM ZV serAlong)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK IsLawOfLog mvExp_add)
open MvPowerSeries
open Pair
open Formalism.L2.Th1.D.BiextensionAlongSeries
variable {K : Type} [NormedField K]
namespace Formalism.L2.Th1.D.BiextensionAlongSeries
theorem _root_.solution [IsUltrametricDist K] [CharZero K] {ι κ : Type} [Finite ι] (e : ι → κ)
    {f g : MvPowerSeries ι K} (h : Simeq f g) : Simeq (serAlong e f) (serAlong e g) :=
  (Formalism.InvariantFactorPaths.G7.Top.simeqRules K ι).2.2.2.2 κ f g _ (fun i => constantCoeff_X (e i))
    (fun i => Formalism.InvariantFactorPaths.G7.TwoS.integral_X (e i)) h
end Formalism.L2.Th1.D.BiextensionAlongSeries
