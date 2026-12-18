-- Prove2me | Definitions.hex_88.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCountStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCountStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T05:30:31.961625+00:00
-- url     : https://prove2.me/theorems/881ccdc4-b8ec-5fe9-9e95-de7fa44c36b1
-- title:
--   Harris Taylor First Order Deformations Basis Count Statement
-- statement:
--   Definitions and structural lemmas for Harris Taylor First Order Deformations Basis Count Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorFirstOrderDeformationsBasisCountStatement.lean

import Mathlib
import Definitions.hex_75.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCount
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


