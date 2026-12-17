-- Prove2me | Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationTower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationTower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:14.758249+00:00
-- url     : https://prove2.me/theorems/70ce24fe-7b9d-547b-95ce-3e56bf5ca80e
-- title:
--   Formal Algebraisation Tower
-- statement:
--   Definitions and structural lemmas for Formal Algebraisation Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalAlgebraisationTower.lean

import Mathlib
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_fb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerSquaresStatement
import Definitions.hex_04.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReductionClosedSubschemeIffIdealEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.FormalAlg


