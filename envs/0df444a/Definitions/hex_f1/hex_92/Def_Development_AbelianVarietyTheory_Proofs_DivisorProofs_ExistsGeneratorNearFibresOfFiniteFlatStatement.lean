-- Prove2me | Definitions.hex_f1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorNearFibresOfFiniteFlatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorNearFibresOfFiniteFlatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:04.064926+00:00
-- url     : https://prove2.me/theorems/f192381e-42e5-55b4-8769-d2454c68b1f8
-- title:
--   Exists Generator Near Fibres Of Finite Flat Statement
-- statement:
--   Definitions and structural lemmas for Exists Generator Near Fibres Of Finite Flat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorNearFibresOfFiniteFlatStatement.lean

import Mathlib
import Definitions.hex_ab.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorNearFibresOfFiniteFlat
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


