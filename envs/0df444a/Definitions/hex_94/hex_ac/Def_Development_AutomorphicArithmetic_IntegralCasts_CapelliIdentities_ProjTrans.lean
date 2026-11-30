-- Prove2me | Definitions.hex_94.hex_ac.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjTrans
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProjTrans
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:55:44.402524+00:00
-- url     : https://prove2.me/theorems/94ace057-9bce-48a3-9c6d-dfe91175100b
-- title:
--   Proj Trans
-- statement:
--   Definitions and structural lemmas for Proj Trans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProjTrans.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
def UpperTheory.Reformulated.B.Qi50.proj {P : ℕ → Type 1} (t : (j : ℕ) → P (j + 1) → P j)
    {i j : ℕ} (h : i ≤ j) : P j → P i :=
  Nat.leRec (motive := fun j _ => P j → P i) id (fun k _ f => f ∘ t k) h


