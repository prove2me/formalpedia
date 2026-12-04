-- Prove2me | Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridDenominatorBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridDenominatorBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:27.02139+00:00
-- url     : https://prove2.me/theorems/25ab6be2-69db-5572-9bf8-4485f9c43bb3
-- title:
--   Projector Grid Denominator Bound
-- statement:
--   Definitions and structural lemmas for Projector Grid Denominator Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridDenominatorBound.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut.GridIntProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
def IntOn (L M : Submodule ℤ V) (c : ℕ) (U : Module.End ℚ V) : Prop := ∀ x ∈ L, ((c : ℕ) : ℤ) • U x ∈ M
end GlobalTheory.LeviCut.GridIntProof
namespace GlobalTheory.LeviCut
end GlobalTheory.LeviCut


