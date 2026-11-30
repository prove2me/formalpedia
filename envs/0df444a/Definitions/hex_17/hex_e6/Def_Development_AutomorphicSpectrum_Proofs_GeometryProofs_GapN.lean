-- Prove2me | Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:39:16.346249+00:00
-- url     : https://prove2.me/theorems/17e6cb9f-0710-56df-9950-d8bc6ead93df
-- title:
--   Gap N
-- statement:
--   Definitions and structural lemmas for Gap N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GapN.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.ExRefEff
def gapN {Ψ : Type} {N : ℕ} (ν : Ψ × Fin N → ℤ) : Option (Ψ × Fin N) → ℤ
  | none => 0
  | some p => ν p - if h : (p.2 : ℕ) + 1 < N then ν (p.1, ⟨p.2 + 1, h⟩) else 0
end GlobalTheory.CompanionTheory.Ar.ExRefEff


