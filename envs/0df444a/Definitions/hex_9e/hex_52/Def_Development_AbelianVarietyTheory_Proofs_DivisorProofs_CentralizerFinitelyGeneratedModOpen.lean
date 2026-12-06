-- Prove2me | Definitions.hex_9e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFinitelyGeneratedModOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:59:06.705512+00:00
-- url     : https://prove2.me/theorems/9e523a80-a52d-56e5-bc22-341a20b09248
-- title:
--   Centralizer Finitely Generated Mod Open
-- statement:
--   Definitions and structural lemmas for Centralizer Finitely Generated Mod Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFinitelyGeneratedModOpen.lean

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_7a.hex_df.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtA
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerBoundedValuationKernelStatement
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosetsStatement
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteGenerationTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKRes ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
namespace GlobalTheory.CentFG
end GlobalTheory.CentFG


