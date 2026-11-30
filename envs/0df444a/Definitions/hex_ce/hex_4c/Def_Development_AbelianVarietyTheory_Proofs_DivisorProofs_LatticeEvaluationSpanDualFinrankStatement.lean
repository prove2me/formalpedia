-- Prove2me | Definitions.hex_ce.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEvaluationSpanDualFinrankStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEvaluationSpanDualFinrankStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:50.859842+00:00
-- url     : https://prove2.me/theorems/ce4c2f36-efe8-53ad-93da-a57bd8f5af2f
-- title:
--   Lattice Evaluation Span Dual Finrank Statement
-- statement:
--   Definitions and structural lemmas for Lattice Evaluation Span Dual Finrank Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEvaluationSpanDualFinrankStatement.lean

import Mathlib
import Definitions.hex_84.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEvaluationSpanDualFinrank
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


