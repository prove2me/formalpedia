-- Prove2me | Definitions.hex_30.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CaspowExpand
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_CaspowExpand
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:02:03.35581+00:00
-- url     : https://prove2.me/theorems/30eab8b7-efd3-5205-8d4b-f3c48c428490
-- title:
--   Caspow Expand
-- statement:
--   Definitions and structural lemmas for Caspow Expand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CaspowExpand.lean

import Mathlib
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IterateOnePlusCasOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.TypeSum
open GlobalTheory.LowTypeDetermined
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
end GlobalTheory.TypeSum


