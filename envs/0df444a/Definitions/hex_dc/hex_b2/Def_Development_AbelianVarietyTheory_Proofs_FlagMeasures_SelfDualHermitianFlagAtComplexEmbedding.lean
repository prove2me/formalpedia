-- Prove2me | Definitions.hex_dc.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbedding
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:46.085239+00:00
-- url     : https://prove2.me/theorems/dcb2f0d4-6502-574a-88b6-a7588ae58bb8
-- title:
--   Self Dual Hermitian Flag At Complex Embedding
-- statement:
--   Definitions and structural lemmas for Self Dual Hermitian Flag At Complex Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualHermitianFlagAtComplexEmbedding.lean

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_45.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MainTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
namespace GlobalTheory.LocDual
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.LocDual


