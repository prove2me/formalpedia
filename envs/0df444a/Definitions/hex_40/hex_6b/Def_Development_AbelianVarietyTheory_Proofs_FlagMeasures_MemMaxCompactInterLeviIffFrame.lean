-- Prove2me | Definitions.hex_40.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:46:36.055309+00:00
-- url     : https://prove2.me/theorems/406b4ee2-1e52-5f3b-aeaa-51e228d3735e
-- title:
--   Mem Max Compact Inter Levi Iff Frame
-- statement:
--   Definitions and structural lemmas for Mem Max Compact Inter Levi Iff Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemMaxCompactInterLeviIffFrame.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
namespace GlobalTheory.FlagLeviRange
variable {n a : ℕ} {j : Fin a → ℕ}
noncomputable def proj (T : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (l : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ univ.filter (fun i : Fin a => i.val < l), T i * (T i)ᴴ
end GlobalTheory.FlagLeviRange


