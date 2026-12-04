-- Prove2me | Definitions.hex_ac.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsProperModelOfExtendsFibreIsogenyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsProperModelOfExtendsFibreIsogenyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:59:16.034693+00:00
-- url     : https://prove2.me/theorems/ac119ee2-c4ae-568a-834d-3bde35f636d5
-- title:
--   Is Proper Model Of Extends Fibre Isogeny Statement
-- statement:
--   Definitions and structural lemmas for Is Proper Model Of Extends Fibre Isogeny Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsProperModelOfExtendsFibreIsogenyStatement.lean

import Mathlib
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsProperModelOfExtendsFibreIsogeny
import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral


