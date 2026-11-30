-- Prove2me | Definitions.hex_49.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CubeSignEmb
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CubeSignEmb
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:04.701061+00:00
-- url     : https://prove2.me/theorems/49ad61fb-bb08-45a5-bddf-63c05861c922
-- title:
--   Cube Sign Emb
-- statement:
--   Definitions and structural lemmas for Cube Sign Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CubeSignEmb.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qh71.cubeSign :
    {ι : Type} → [LinearOrder ι] → Finset ι → ι → ℤ :=
    fun {ι : Type} [LinearOrder ι] (t : Finset ι) (i : ι) ↦ (-1 : ℤ) ^ {x ∈ t | x < i}.card


