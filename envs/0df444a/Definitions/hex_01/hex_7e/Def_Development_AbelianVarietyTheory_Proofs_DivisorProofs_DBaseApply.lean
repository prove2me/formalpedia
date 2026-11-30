-- Prove2me | Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:34.180605+00:00
-- url     : https://prove2.me/theorems/017e384e-d632-4fc3-ad06-f724029e5583
-- title:
--   DBase Apply
-- statement:
--   Definitions and structural lemmas for DBase Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DBaseApply.lean

import Mathlib
import Definitions.hex_b4.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormPoint_049da9a0b6d9fde7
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
open GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm.Fibrewise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
def dBase (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)) : Ext (n + n + g) :=
  ∑ j, (d10 ψ b (β j) • wedge (dt g j) w + d01 ψ b (β j) • wedge (dtb g j) w)
end GlobalTheory.TorsionForm.Fibrewise


