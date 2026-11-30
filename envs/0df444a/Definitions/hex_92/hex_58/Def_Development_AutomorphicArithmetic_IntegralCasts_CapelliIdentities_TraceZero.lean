-- Prove2me | Definitions.hex_92.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceZero
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:55:42.158812+00:00
-- url     : https://prove2.me/theorems/9258ad46-de4a-4b0b-ad68-719e2ecb11e8
-- title:
--   Trace Zero
-- statement:
--   Definitions and structural lemmas for Trace Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TraceZero.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qf25.modFun :
    {O M ι : Type} → [inst : CommRing O] → [inst_1 : AddCommGroup M] → [_root_.Module O M] → _root_.Module O (ι → M) :=
    fun {O M ι : Type} [CommRing O] [AddCommGroup M] [_root_.Module O M] ↦ Pi.Function.module ι O M
attribute [local instance] UpperTheory.Reformulated.B.Qf25.modFun


