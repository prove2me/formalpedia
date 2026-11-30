-- Prove2me | Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointIntegralIntegralCellAnyModel
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointIntegralIntegralCellAnyModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:55:12.92782+00:00
-- url     : https://prove2.me/theorems/ac9450e5-11b8-5238-9dd3-09c4e64d6347
-- title:
--   Framed Point Integral Integral Cell Any Model
-- statement:
--   Definitions and structural lemmas for Framed Point Integral Integral Cell Any Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FramedPointIntegralIntegralCellAnyModel.lean

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_98.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FramedPointVectorsIntegralInCell
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralGeneratorChartPointNoInvertStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
end GlobalTheory.Reg


