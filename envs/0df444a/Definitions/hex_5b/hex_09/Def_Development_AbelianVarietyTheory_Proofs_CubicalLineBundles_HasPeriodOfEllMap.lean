-- Prove2me | Definitions.hex_5b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasPeriodOfEllMap
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasPeriodOfEllMap
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:15:36.520501+00:00
-- url     : https://prove2.me/theorems/5b090116-d8b0-51e7-bf18-23c2bfa5ee89
-- title:
--   Has Period Of Ell Map
-- statement:
--   Definitions and structural lemmas for Has Period Of Ell Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/HasPeriodOfEllMap.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeCompStatement
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
end GlobalTheory.CM


