-- Prove2me | Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:26.207598+00:00
-- url     : https://prove2.me/theorems/5ecf4f1d-e9bb-5654-8d91-c8cc1a3ca0a3
-- title:
--   Free N
-- statement:
--   Definitions and structural lemmas for Free N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FreeN.lean

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
noncomputable section
namespace GlobalTheory.SymBridge
def FreeN (k₀ rS r t p p' : ℕ) : Prop :=
  if p < r then (if p' < r then p ≠ p' ∧ symIdx k₀ rS p < symIdx k₀ rS p' ∧ ¬ (p' = k₀ + rS ∧ p < k₀) else True)
  else (if p' < r then False else (p - r) / t ≤ (p' - r) / t)
end GlobalTheory.SymBridge


