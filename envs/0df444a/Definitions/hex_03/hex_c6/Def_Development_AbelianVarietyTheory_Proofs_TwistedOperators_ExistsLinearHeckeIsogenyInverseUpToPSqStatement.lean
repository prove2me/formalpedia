-- Prove2me | Definitions.hex_03.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSqStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:50.110636+00:00
-- url     : https://prove2.me/theorems/03c6580e-4238-520b-a489-cb058edd0b29
-- title:
--   Exists Linear Hecke Isogeny Inverse Up To PSq Statement
-- statement:
--   Definitions and structural lemmas for Exists Linear Hecke Isogeny Inverse Up To PSq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLinearHeckeIsogenyInverseUpToPSqStatement.lean

import Mathlib
import Definitions.hex_df.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearHeckeIsogenyInverseUpToPSq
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


