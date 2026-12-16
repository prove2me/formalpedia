-- Prove2me | Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulPulledBackFunctionsGenericFibreEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulPulledBackFunctionsGenericFibreEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:09.101321+00:00
-- url     : https://prove2.me/theorems/33a66bd1-4db8-544d-89f0-05eb2c947d06
-- title:
--   Sum Mul Pulled Back Functions Generic Fibre Eq Statement
-- statement:
--   Definitions and structural lemmas for Sum Mul Pulled Back Functions Generic Fibre Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMulPulledBackFunctionsGenericFibreEqStatement.lean

import Mathlib
import Definitions.hex_4c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMulPulledBackFunctionsGenericFibreEq
import Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLIPreimageMono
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


