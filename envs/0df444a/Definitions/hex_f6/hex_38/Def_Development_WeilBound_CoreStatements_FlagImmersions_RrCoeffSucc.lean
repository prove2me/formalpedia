-- Prove2me | Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:44.504285+00:00
-- url     : https://prove2.me/theorems/f638e3c0-4729-5ba4-952e-ad7057ec0662
-- title:
--   Rr Coeff Succ
-- statement:
--   Definitions and structural lemmas for Rr Coeff Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace RootFieldNumerics.M5
section Rem
variable {R : Type} [CommRing R]
def rr (w : ℕ → R) : ℕ → ℕ → R[X]
  | 0, N => if N = 0 then 0 else 1
  | _ + 1, 0 => 0
  | m + 1, N + 1 => C (w N) * rr w m (N + 1) + (X - C (w N)) * rr w m N
end Rem
def cnt (n d N : ℕ) : ℕ :=
  if n < N then (if d = 0 then 1 else (n + d).choose n * (d - 1).choose (N - 1 - n)) else 0
end RootFieldNumerics.M5


