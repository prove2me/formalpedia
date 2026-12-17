-- Prove2me | Definitions.hex_59.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFunctionsExistsGlobalFunctionOfThickeningsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFunctionsExistsGlobalFunctionOfThickeningsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:35:46.253934+00:00
-- url     : https://prove2.me/theorems/590701f4-d0e9-58bc-b683-8581d879f8eb
-- title:
--   Formal Functions Exists Global Function Of Thickenings Statement
-- statement:
--   Definitions and structural lemmas for Formal Functions Exists Global Function Of Thickenings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFunctionsExistsGlobalFunctionOfThickeningsStatement.lean

import Mathlib
import Definitions.hex_27.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFunctionsExistsGlobalFunctionOfThickenings
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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


