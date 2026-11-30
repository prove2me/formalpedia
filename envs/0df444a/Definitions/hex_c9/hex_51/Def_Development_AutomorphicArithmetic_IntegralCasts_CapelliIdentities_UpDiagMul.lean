-- Prove2me | Definitions.hex_c9.hex_51.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpDiagMul
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpDiagMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:55:40.219368+00:00
-- url     : https://prove2.me/theorems/c9511aa6-b9e6-4335-8b00-2093b57e2fb1
-- title:
--   Up Diag Mul
-- statement:
--   Definitions and structural lemmas for Up Diag Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UpDiagMul.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qe40.M4 :
    Type → Type :=
    fun (R : Type) ↦ Matrix (Fin (4 : ℕ)) (Fin (4 : ℕ)) R
noncomputable def UpperTheory.Reformulated.B.Qe40.IsUp :
    {R : Type} → [CommRing R] → UpperTheory.Reformulated.B.Qe40.M4 R → Prop :=
    fun {R : Type} [CommRing R] (X : UpperTheory.Reformulated.B.Qe40.M4 R) ↦ ∀ (i j : Fin (4 : ℕ)), j < i → X i j = (0 : R)


