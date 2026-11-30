-- Prove2me | Definitions.hex_a7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullbackStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:33:32.559341+00:00
-- url     : https://prove2.me/theorems/a76367c6-aed0-5d70-98e4-992eb800bb34
-- title:
--   Uniformised One Form Evaluation Linear Pullback Statement
-- statement:
--   Definitions and structural lemmas for Uniformised One Form Evaluation Linear Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedOneFormEvaluationLinearPullbackStatement.lean

import Mathlib
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationLinearPullback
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


