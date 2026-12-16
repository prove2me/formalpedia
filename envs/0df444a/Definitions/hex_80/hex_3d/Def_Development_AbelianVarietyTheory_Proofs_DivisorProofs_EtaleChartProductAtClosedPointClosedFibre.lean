-- Prove2me | Definitions.hex_80.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChartProductAtClosedPointClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChartProductAtClosedPointClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:37.305493+00:00
-- url     : https://prove2.me/theorems/803d2171-fdd4-5935-9a70-b9fc795da68f
-- title:
--   Etale Chart Product At Closed Point Closed Fibre
-- statement:
--   Definitions and structural lemmas for Etale Chart Product At Closed Point Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleChartProductAtClosedPointClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_b6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesDescendAlongProperMapStatement
import Definitions.hex_f8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImageStatement
import Definitions.hex_b7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemFibreOfGeometricLiftingStatement
import Definitions.hex_b7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoordsLiftImmersionStatement
import Definitions.hex_51.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateMapEtaleNearProperFibreStatement
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenEtaleRestrictOfUniversallyClosedStatement
import Definitions.hex_5f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackMorphismRestrictImageOfRestrictRestricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.EtChart
end GlobalTheory.Mum.EtChart
namespace GlobalTheory.Mum
end GlobalTheory.Mum


