-- Prove2me | Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsNearClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsNearClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:46:05.747667+00:00
-- url     : https://prove2.me/theorems/81490f86-31fe-57c7-b548-97094b2ef1da
-- title:
--   Semi Abelian Descends Near Closed Fibre
-- statement:
--   Definitions and structural lemmas for Semi Abelian Descends Near Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDescendsNearClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSome
import Definitions.hex_a6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSectionTranslatesCoverSemiAbelianStatement
import Definitions.hex_aa.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIsOpenImmersionOverBaseStatement
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothNeighbourhoodTranslatesCoverGroupStatement
import Definitions.hex_86.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentDatumCarriesTranslateChartStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfChartsPulledBackFromFlatStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


