-- Prove2me | Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:39:00.673119+00:00
-- url     : https://prove2.me/theorems/d06b095c-4ce0-472d-a000-e31ac990895a
-- title:
--   Frame At Apply
-- statement:
--   Definitions and structural lemmas for Frame At Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameAtApply.lean

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
namespace GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def frameAt (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (b : E) :
    Ext (n + n + g) →L[ℂ] Ext (n + n + g) :=
  frameMap n (den γ (τ b))
def gauge (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (s : Pt E g → Ext (n + n + g))
    (Q : Pt E g) : Ext (n + n + g) :=
  frameAt n τ γ Q.1 (s (reframe τ γ Q))
end GlobalTheory.TorsionForm.Gauge


