-- Prove2me | Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValuesDetOmegaDeltaUnitAffineOpensStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValuesDetOmegaDeltaUnitAffineOpensStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:39.021779+00:00
-- url     : https://prove2.me/theorems/adca5a50-d47e-54e3-b23e-9d1b9b1513bf
-- title:
--   Key Values Det Omega Delta Unit Affine Opens Statement
-- statement:
--   Definitions and structural lemmas for Key Values Det Omega Delta Unit Affine Opens Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KeyValuesDetOmegaDeltaUnitAffineOpensStatement.lean

import Mathlib
import Definitions.hex_f4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValuesDetOmegaDeltaUnitAffineOpens
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


