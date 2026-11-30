-- Prove2me | Definitions.hex_1b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGram
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGram
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:21:05.131093+00:00
-- url     : https://prove2.me/theorems/1b63179d-533e-59aa-a273-4dbd8160cca5
-- title:
--   Exists Smul Local Witt Free Tuple Gram
-- statement:
--   Definitions and structural lemmas for Exists Smul Local Witt Free Tuple Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmulLocalWittFreeTupleGram.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_26.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrameStatement
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulRatTupEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
namespace GlobalTheory.LocalWittFree
end GlobalTheory.LocalWittFree


