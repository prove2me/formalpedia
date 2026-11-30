-- Prove2me | Definitions.hex_de.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PzIffPos
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PzIffPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:25:03.017723+00:00
-- url     : https://prove2.me/theorems/dee79973-27be-4c9c-8b7d-0b96ac236556
-- title:
--   Pz Iff Pos
-- statement:
--   Definitions and structural lemmas for Pz Iff Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PzIffPos.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qh60.Pz :
    {R : Type} → [inst : Ring R] → [Algebra ℝ R] → R → Prop :=
    fun {R : Type} [Ring R] [Algebra ℝ R] (t : R) ↦
      ∃ (s : Finset ℝ),
        (∀ l ∈ s, (0 : ℝ) < l) ∧
          (Polynomial.aeval t : Polynomial ℝ → R) (∏ l ∈ s, (Polynomial.X - (Polynomial.C : ℝ → Polynomial ℝ) l)) = (0 : R)


