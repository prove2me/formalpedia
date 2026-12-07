-- Prove2me | Definitions.hex_9f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharPSpecialisationSmoothCommGroupCurveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharPSpecialisationSmoothCommGroupCurveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:15.266112+00:00
-- url     : https://prove2.me/theorems/9f918aa2-3f2d-551d-bc09-85b119435b2c
-- title:
--   Exists Char PSpecialisation Smooth Comm Group Curve Statement
-- statement:
--   Definitions and structural lemmas for Exists Char PSpecialisation Smooth Comm Group Curve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharPSpecialisationSmoothCommGroupCurveStatement.lean

import Mathlib
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharPSpecialisationSmoothCommGroupCurve
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


