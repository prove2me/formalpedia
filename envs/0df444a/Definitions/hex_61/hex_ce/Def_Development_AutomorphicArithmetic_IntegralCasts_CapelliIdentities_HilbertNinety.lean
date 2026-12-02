-- Prove2me | Definitions.hex_61.hex_ce.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HilbertNinety
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HilbertNinety
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:36:30.335873+00:00
-- url     : https://prove2.me/theorems/61ce3c8f-3f46-517a-aedf-96780b2e2465
-- title:
--   Hilbert Ninety
-- statement:
--   Definitions and structural lemmas for Hilbert Ninety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HilbertNinety.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.HilbertNinetyCapelliIdentities.G.{u_1, u_2} :
    (F : Type u_1) → (Ω : Type u_2) → [inst : Field F] → [inst_1 : Field Ω] → [Algebra F Ω] → Type u_2 :=
    fun (F : Type u_1) (Ω : Type u_2) [Field F] [Field Ω] [Algebra F Ω] ↦ Gal(Ω/F)


