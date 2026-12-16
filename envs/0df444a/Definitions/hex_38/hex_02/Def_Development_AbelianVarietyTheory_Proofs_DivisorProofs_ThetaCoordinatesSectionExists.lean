-- Prove2me | Definitions.hex_38.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCoordinatesSectionExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCoordinatesSectionExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:40:21.413244+00:00
-- url     : https://prove2.me/theorems/3802058d-9fe5-5d4f-b243-ba3490430286
-- title:
--   Theta Coordinates Section Exists
-- statement:
--   Definitions and structural lemmas for Theta Coordinates Section Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaCoordinatesSectionExists.lean

import Mathlib
import Definitions.hex_ad.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSecZero
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedLineBundleSectionOverCoverStatement
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLocalSectionEqOfGenericFibreStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedSectionGenericValueNonvanishingStatement
import Definitions.hex_3d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSectionThetaQuotientProjChartStatement
import Definitions.hex_4d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaSectionsRatioCoordinatesOverlapStatement
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UMin.ThBdl
open ProjSpace
end GlobalTheory.UMin.ThBdl
namespace GlobalTheory.UMin.ThBdl
open ProjSpace
end GlobalTheory.UMin.ThBdl
namespace GlobalTheory.UMin.ThBdl
end GlobalTheory.UMin.ThBdl
namespace GlobalTheory.UMin.ThBdl
open ProjSpace
end GlobalTheory.UMin.ThBdl


