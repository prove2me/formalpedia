-- Prove2me | solution 1 for UpperTheory.riesz_representation_sesquilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:38:02.196083+00:00
-- url     : https://prove2.me/submissions/be9708a6-d255-4fe6-8f6c-9ff06ec7063b

import Mathlib
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RieszRepresentationSesquilinear
import Definitions.hex_7b.hex_98.Def_Development_AutomorphicArithmetic_AdelicQuotients_RieszRepresentationSesquilinear
import Theorems.hex_5d.hex_d6.Thm_UpperTheory_Reformulated_B_Qh51_riesz_representation_sesquilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory
theorem _root_.solution :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), (∀ a b, B b a = star (B a b)) → (∀ a, a ≠ 0 → 0 < (B a a).re) → ∀ L : V →ₗ⋆[ℂ] ℂ, ∃ u, ∀ b, L b = B u b :=
  _root_.UpperTheory.Reformulated.B.Qh51.riesz_representation_sesquilinear
end UpperTheory
