-- Prove2me | Definitions.hex_de.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolyPowersRatios
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharpolyPowersRatios
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:35.028943+00:00
-- url     : https://prove2.me/theorems/de356bfb-6080-5ef1-a20c-041d891c2905
-- title:
--   Charpoly Powers Ratios
-- statement:
--   Definitions and structural lemmas for Charpoly Powers Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CharpolyPowersRatios.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.CharpolyPowersRatios.FreeRatios :
    {κ ι : Type} → [inst : Field κ] → (ι → κˣ) → Prop :=
    fun {κ ι : Type} [Field κ] (α : ι → κˣ) ↦ ∀ (i j : ι), i ≠ j → ∀ (m : ℕ), (0 : ℕ) < m → α i ^ m ≠ α j ^ m


