-- Prove2me | Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FibreIsogenyPairDefinedOverFiniteSubextensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FibreIsogenyPairDefinedOverFiniteSubextensionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:03.258487+00:00
-- url     : https://prove2.me/theorems/e0fb8af4-cdfb-54b8-a00c-6c03af05878d
-- title:
--   Fibre Isogeny Pair Defined Over Finite Subextension Statement
-- statement:
--   Definitions and structural lemmas for Fibre Isogeny Pair Defined Over Finite Subextension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FibreIsogenyPairDefinedOverFiniteSubextensionStatement.lean

import Mathlib
import Definitions.hex_7f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FibreIsogenyPairDefinedOverFiniteSubextension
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


