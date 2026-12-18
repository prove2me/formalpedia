-- Prove2me | Definitions.hex_2c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalFiniteFreeReducesToDeRhamStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalFiniteFreeReducesToDeRhamStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:31:22.799496+00:00
-- url     : https://prove2.me/theorems/2cd23ccd-99b7-504e-837b-55d7efefd3dd
-- title:
--   Crystal Finite Free Reduces To De Rham Statement
-- statement:
--   Definitions and structural lemmas for Crystal Finite Free Reduces To De Rham Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalFiniteFreeReducesToDeRhamStatement.lean

import Mathlib
import Definitions.hex_7b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalFiniteFreeReducesToDeRham
import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory


