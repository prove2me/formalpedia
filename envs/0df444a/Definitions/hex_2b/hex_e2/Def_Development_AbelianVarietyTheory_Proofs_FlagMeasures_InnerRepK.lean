-- Prove2me | Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:16:42.002815+00:00
-- url     : https://prove2.me/theorems/2be2bad5-15c6-4805-9835-8704395bd0c3
-- title:
--   Inner Rep K
-- statement:
--   Definitions and structural lemmas for Inner Rep K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InnerRepK.lean

import Mathlib
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Dec.FormF
variable {n : ℕ}
end GlobalTheory.Dec.FormF


