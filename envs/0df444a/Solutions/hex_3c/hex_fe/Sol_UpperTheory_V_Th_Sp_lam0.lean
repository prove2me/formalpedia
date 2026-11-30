-- Prove2me | solution 1 for UpperTheory.V.Th.Sp.lam0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:38:26.21516+00:00
-- url     : https://prove2.me/submissions/4b904417-191c-4a6c-85cd-2663f215478c

import Mathlib
import Definitions.hex_bf.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Lam0
import Definitions.hex_4b.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_Lam0
import Theorems.hex_e8.hex_17.Thm_UpperTheory_Reformulated_B_Qf1_lam0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
namespace UpperTheory.V.Th.Sp
theorem _root_.solution :
    ∀ (O B M : Type) [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] [AddCommGroup M] [Module B M] [Module.Finite B M] (x : B →ₐ[O] O), Module.annihilator B M ≤ RingHom.ker x → ∃ (lam : M →+ O) (m₀ : M), (∀ (a : B) m, lam (a • m) = x a * lam m) ∧ lam m₀ ≠ 0 :=
  _root_.UpperTheory.Reformulated.B.Qf1.lam0
end UpperTheory.V.Th.Sp
