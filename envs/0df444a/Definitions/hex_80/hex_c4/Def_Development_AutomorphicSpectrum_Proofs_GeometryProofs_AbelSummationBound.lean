-- Prove2me | Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:07:08.718847+00:00
-- url     : https://prove2.me/theorems/80c464a0-081b-4f75-934b-45668d1eb983
-- title:
--   Abel Summation Bound
-- statement:
--   Definitions and structural lemmas for Abel Summation Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
namespace GlobalTheory.CompanionTheory.AbelBounds
noncomputable def ext0 {N : ℕ} (f : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then f ⟨k, h⟩ else 0
end GlobalTheory.CompanionTheory.AbelBounds


