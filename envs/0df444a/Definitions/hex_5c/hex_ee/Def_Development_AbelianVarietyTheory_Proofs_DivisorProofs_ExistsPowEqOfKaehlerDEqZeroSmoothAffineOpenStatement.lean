-- Prove2me | Definitions.hex_5c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroSmoothAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroSmoothAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:40:59.9202+00:00
-- url     : https://prove2.me/theorems/5cee7b52-3a44-59f7-80d1-40f83dc1018c
-- title:
--   Exists Pow Eq Of Kaehler DEq Zero Smooth Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Exists Pow Eq Of Kaehler DEq Zero Smooth Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowEqOfKaehlerDEqZeroSmoothAffineOpenStatement.lean

import Mathlib
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroSmoothAffineOpen
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


