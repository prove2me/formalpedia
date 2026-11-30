-- Prove2me | Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityLeviCharGeometricLemmaCe
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityLeviCharGeometricLemmaCe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:36:06.256539+00:00
-- url     : https://prove2.me/theorems/c307753a-85c4-5fc4-9cd5-119e7a39078f
-- title:
--   Jordan Holder Multiplicity Levi Char Geometric Lemma Ce
-- statement:
--   Definitions and structural lemmas for Jordan Holder Multiplicity Levi Char Geometric Lemma Ce, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityLeviCharGeometricLemmaCe.lean

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_71.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOneStatement
import Definitions.hex_97.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicInductionDetCharactersRankOneEquivStatement
import Definitions.hex_48.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTensorEquivLeviCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
namespace GlobalTheory.SmGL.Exponents
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SmGL.Exponents


