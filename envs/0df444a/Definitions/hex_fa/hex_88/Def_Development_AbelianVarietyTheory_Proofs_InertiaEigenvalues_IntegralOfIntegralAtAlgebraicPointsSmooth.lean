-- Prove2me | Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfIntegralAtAlgebraicPointsSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfIntegralAtAlgebraicPointsSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:23:39.190857+00:00
-- url     : https://prove2.me/theorems/fa888242-c863-41d2-8309-b9b734ef129b
-- title:
--   Integral Of Integral At Algebraic Points Smooth
-- statement:
--   Definitions and structural lemmas for Integral Of Integral At Algebraic Points Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralOfIntegralAtAlgebraicPointsSmooth.lean

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Definitions.hex_f2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPointThrough
import Definitions.hex_91.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsMaximalTensorProductOfIsLocalHom
import Definitions.hex_6e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegralCoeffZeroMulOfAevalInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
namespace GlobalTheory.ChartIntegral
open GlobalTheory.Reg.NormalCharts GlobalTheory.PlaceCompletion
end GlobalTheory.ChartIntegral


