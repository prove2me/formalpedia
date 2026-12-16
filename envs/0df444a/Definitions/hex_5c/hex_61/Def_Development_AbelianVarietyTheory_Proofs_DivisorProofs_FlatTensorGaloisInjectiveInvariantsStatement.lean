-- Prove2me | Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorGaloisInjectiveInvariantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorGaloisInjectiveInvariantsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:49:44.565925+00:00
-- url     : https://prove2.me/theorems/5c61b6b7-9ea8-5a81-bc90-7bfe903f2335
-- title:
--   Flat Tensor Galois Injective Invariants Statement
-- statement:
--   Definitions and structural lemmas for Flat Tensor Galois Injective Invariants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorGaloisInjectiveInvariantsStatement.lean

import Mathlib
import Definitions.hex_5d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorGaloisInjectiveInvariants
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


