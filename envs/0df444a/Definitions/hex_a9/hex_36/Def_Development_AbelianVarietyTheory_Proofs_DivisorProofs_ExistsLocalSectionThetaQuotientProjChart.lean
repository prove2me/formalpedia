-- Prove2me | Definitions.hex_a9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSectionThetaQuotientProjChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSectionThetaQuotientProjChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:49.699098+00:00
-- url     : https://prove2.me/theorems/a9363152-cf49-5f47-a969-a7366ee36b19
-- title:
--   Exists Local Section Theta Quotient Proj Chart
-- statement:
--   Definitions and structural lemmas for Exists Local Section Theta Quotient Proj Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSectionThetaQuotientProjChart.lean

import Mathlib
import Definitions.hex_ad.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSecZero
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_f5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueAndLinearInSection
import Definitions.hex_f2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartCoordinateRatioMemModelRingStatement
import Definitions.hex_50.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdNoetherianIntegrallyClosedStatement
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenImmersionSpecRingOnAffineStatement
import Definitions.hex_11.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendRegularThetaSectionAnyFractionFieldStatement
import Definitions.hex_7f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSectionOfOpenImmersionSpecStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open GlobalTheory.ProjSpace GlobalTheory.UMin.ThBdl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UMin.ThBdl
end GlobalTheory.UMin.ThBdl


