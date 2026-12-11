-- Prove2me | Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanImageInterOfFlatLinearlyDisjoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanImageInterOfFlatLinearlyDisjoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T05:22:31.880016+00:00
-- url     : https://prove2.me/theorems/7f0f18c0-41be-51a9-97cf-8b6345b61c74
-- title:
--   Span Image Inter Of Flat Linearly Disjoint
-- statement:
--   Definitions and structural lemmas for Span Image Inter Of Flat Linearly Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanImageInterOfFlatLinearlyDisjoint.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Desc
open TensorProduct
namespace GlobalTheory.FlatSpanInter
variable {R R₁ F F₁ : Type} [CommRing R] [IsDomain R] [CommRing R₁] [Field F] [CommRing F₁]
  [Algebra R R₁] [Algebra R F] [Algebra R₁ F₁] [Algebra R F₁] [IsScalarTower R R₁ F₁]
end GlobalTheory.FlatSpanInter


