-- Prove2me | Definitions.hex_38.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrime
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:40:58.742313+00:00
-- url     : https://prove2.me/theorems/380a3f76-510f-512c-8644-514d0d2b5151
-- title:
--   Even Theta Function Cm Lattice Integral Split Prime
-- statement:
--   Definitions and structural lemmas for Even Theta Function Cm Lattice Integral Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaFunctionCmLatticeIntegralSplitPrime.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOneStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_ee.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfSpanImagQuadraticStatement
import Definitions.hex_44.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsOfChartCoeffBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
noncomputable section
namespace GlobalTheory.MomN
open GlobalTheory.MomOne
open scoped ComplexConjugate
end GlobalTheory.MomN


