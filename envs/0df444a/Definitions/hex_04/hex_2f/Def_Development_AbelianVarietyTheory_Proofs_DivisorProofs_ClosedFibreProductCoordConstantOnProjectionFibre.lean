-- Prove2me | Definitions.hex_04.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordConstantOnProjectionFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:46.260429+00:00
-- url     : https://prove2.me/theorems/042fd584-ab6f-5a17-8687-f073a5d485a1
-- title:
--   Closed Fibre Product Coord Constant On Projection Fibre
-- statement:
--   Definitions and structural lemmas for Closed Fibre Product Coord Constant On Projection Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedFibreProductCoordConstantOnProjectionFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_27.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPointStatement
import Definitions.hex_16.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFibreProductCoordinateIndependentStatement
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


