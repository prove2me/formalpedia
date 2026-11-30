-- Prove2me | Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:54.2188+00:00
-- url     : https://prove2.me/theorems/db375041-4f76-4551-add4-d77d4ad73a2e
-- title:
--   Imports Alt
-- statement:
--   Definitions and structural lemmas for Imports Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ImportsAlt.lean

import Mathlib
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per
open scoped Formalism.Per
namespace GlobalTheory.PSer
variable {l : ℕ} [Fact l.Prime]
def sh (x : Fl l) : ℂ_[l] := ((x.untilt : OC l) : ℂ_[l])
def pw (k : ℤ) (x : Fl l) : Fl l := ((frobeniusEquiv (Fl l) l : RingAut (Fl l)) ^ k : RingAut (Fl l)) x
def lam (h j : ℕ) (x : Fl l) : ℂ_[l] := ∑' n : ℤ, (l : ℂ_[l]) ^ (-n) * sh (pw (n * h + j) x)
def abelian₂ (h j : ℕ) (y : ℕ → Fl l) : ℂ_[l] := ∑' k : ℕ, (l : ℂ_[l]) ^ k * lam h j (y k)
def gam (l : ℕ) [Fact l.Prime] (h j : ℕ) (r : ℝ) : ℝ :=
  ⨆ n : ℤ, ‖(l : ℂ_[l])‖ ^ (-n) * r ^ ((l : ℝ) ^ (n * h + j : ℤ))
end GlobalTheory.PSer
end


