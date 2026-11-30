-- Prove2me | Definitions.hex_a5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolUnitNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:10.46235+00:00
-- url     : https://prove2.me/theorems/a5e33413-8c5b-4a47-9407-abcfb73cf7f3
-- title:
--   Pol Unit Ne Zero
-- statement:
--   Definitions and structural lemmas for Pol Unit Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolUnitNeZero.lean

import Mathlib
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.ZarhinFam
def polUnit (d : ℕ) : ord d :=
  ⟨single (Sum.inl 0) (Sum.inr 0) 1, fun i j => by simp [single]⟩
end GlobalTheory.ZarhinFam


