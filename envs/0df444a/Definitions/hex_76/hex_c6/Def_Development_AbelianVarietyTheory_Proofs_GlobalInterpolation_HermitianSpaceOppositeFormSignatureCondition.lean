-- Prove2me | Definitions.hex_76.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureCondition
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureCondition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:32:05.817343+00:00
-- url     : https://prove2.me/theorems/76c641ee-4371-45c2-a028-8286aaa22aba
-- title:
--   Hermitian Space Opposite Form Signature Condition
-- statement:
--   Definitions and structural lemmas for Hermitian Space Opposite Form Signature Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HermitianSpaceOppositeFormSignatureCondition.lean

import Mathlib
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Matrix
namespace GlobalTheory.NegSpace
end GlobalTheory.NegSpace


