-- Prove2me | Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HeckeMap
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HeckeMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:41:33.98218+00:00
-- url     : https://prove2.me/theorems/333584f6-4172-481f-ba7a-2589a490bc31
-- title:
--   Hecke Map
-- statement:
--   Definitions and structural lemmas for Hecke Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HeckeMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qf17.heckePol :
    {A : Type} → [inst : CommRing A] → ℕ → ℕ → (ℕ → A) → Polynomial A :=
    fun {A : Type} [CommRing A] (n q : ℕ) (a : ℕ → A) ↦
      ∑ j ∈ Finset.range (n + (1 : ℕ)),
        (Polynomial.C : A → Polynomial A) ((-1 : A) ^ j * (↑q : A) ^ (j * (j - (1 : ℕ)) / (2 : ℕ)) * a j) *
          Polynomial.X ^ (n - j)


