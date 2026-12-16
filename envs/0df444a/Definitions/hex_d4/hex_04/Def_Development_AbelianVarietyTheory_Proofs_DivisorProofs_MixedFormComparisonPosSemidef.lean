-- Prove2me | Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:38:05.494995+00:00
-- url     : https://prove2.me/theorems/d4043b9f-0806-5ac0-b85d-7b854bfeea7a
-- title:
--   Mixed Form Comparison Pos Semidef
-- statement:
--   Definitions and structural lemmas for Mixed Form Comparison Pos Semidef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidef.lean

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet
end GlobalTheory.GradedNorm


