-- Prove2me | Definitions.hex_97.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapFactorResidueFieldOfClosedPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:21:10.069521+00:00
-- url     : https://prove2.me/theorems/979b34d1-cfbb-56c4-82b9-8417684762ee
-- title:
--   Sp Map Factor Residue Field Of Closed Point
-- statement:
--   Definitions and structural lemmas for Sp Map Factor Residue Field Of Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapFactorResidueFieldOfClosedPoint.lean

import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


