-- Prove2me | Definitions.hex_f0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIffStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:03:22.889492+00:00
-- url     : https://prove2.me/theorems/f0d70e41-b469-56ac-8e48-7e38b5ef271d
-- title:
--   Exists Fibre Map Base Change And Isogeny Pair Iff Statement
-- statement:
--   Definitions and structural lemmas for Exists Fibre Map Base Change And Isogeny Pair Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFibreMapBaseChangeAndIsogenyPairIffStatement.lean

import Mathlib
import Definitions.hex_41.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFibreMapBaseChangeAndIsogenyPairIff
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


