-- Prove2me | Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsosStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsosStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:49:11.777287+00:00
-- url     : https://prove2.me/theorems/a41daee0-1e5d-53f3-9d94-4a14e9db6be3
-- title:
--   Adic Completion Equivariant Equiv Of Level Isos Statement
-- statement:
--   Definitions and structural lemmas for Adic Completion Equivariant Equiv Of Level Isos Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionEquivariantEquivOfLevelIsosStatement.lean

import Mathlib
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionEquivariantEquivOfLevelIsos
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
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


