-- Prove2me | Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralAdelicVectorsCharacterOrthogonality
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralAdelicVectorsCharacterOrthogonality
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:22:33.96565+00:00
-- url     : https://prove2.me/theorems/7e50ad4c-a922-5043-929a-93f225c13e29
-- title:
--   Integral Adelic Vectors Character Orthogonality
-- statement:
--   Definitions and structural lemmas for Integral Adelic Vectors Character Orthogonality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegralAdelicVectorsCharacterOrthogonality.lean

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal Pointwise
namespace GlobalTheory.SWQ
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
end GlobalTheory.SWQ


