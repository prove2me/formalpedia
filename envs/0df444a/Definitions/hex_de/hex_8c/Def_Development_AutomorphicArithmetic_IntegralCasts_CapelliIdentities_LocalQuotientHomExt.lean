-- Prove2me | Definitions.hex_de.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalQuotientHomExt
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalQuotientHomExt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:32.87431+00:00
-- url     : https://prove2.me/theorems/de8c2db4-dc41-473e-96d6-31156a5b9a3f
-- title:
--   Local Quotient Hom Ext
-- statement:
--   Definitions and structural lemmas for Local Quotient Hom Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocalQuotientHomExt.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.LocalQuotientHomExt.LqR :
    ℕ → Type :=
    fun (q : ℕ) ↦ LaurentPolynomial (Localization.Away (↑q : ℤ))


