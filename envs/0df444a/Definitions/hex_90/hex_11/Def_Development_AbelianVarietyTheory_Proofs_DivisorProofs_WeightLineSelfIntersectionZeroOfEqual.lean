-- Prove2me | Definitions.hex_90.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqual
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T18:00:09.977205+00:00
-- url     : https://prove2.me/theorems/9011bbae-8316-5cf7-8e98-48549e17362a
-- title:
--   Weight Line Self Intersection Zero Of Equal
-- statement:
--   Definitions and structural lemmas for Weight Line Self Intersection Zero Of Equal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineSelfIntersectionZeroOfEqual.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB GlobalTheory.CovTop
namespace GlobalTheory.FlagZ.WeightDrop
end GlobalTheory.FlagZ.WeightDrop


