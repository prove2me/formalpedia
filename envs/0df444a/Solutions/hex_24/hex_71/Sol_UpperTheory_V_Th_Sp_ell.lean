-- Prove2me | solution 1 for UpperTheory.V.Th.Sp.ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:37:16.759037+00:00
-- url     : https://prove2.me/submissions/0e52e70e-faa7-46e2-9c1d-9688537009e5

import Mathlib
import Definitions.hex_94.hex_65.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreFurther
import Definitions.hex_e7.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsBis
import Theorems.hex_44.hex_cd.Thm_UpperTheory_Reformulated_B_Qh12_ell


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
    ∀ (O Λ Γ X : Type) [CommRing O] [CommRing Λ] [Algebra O Λ] [CommGroup Γ] [AddCommGroup X] [Module O X] (th₀ : Λ →ₐ[O] O) (d : Λ →ₗ[O] X) (χ : Γ →* Multiplicative X), (∀ a b, d (a * b) = th₀ a • d b + th₀ b • d a) → ∃ (th : MonoidAlgebra Λ Γ →ₐ[O] O) (ell : MonoidAlgebra Λ Γ →ₗ[O] X), (∀ g a, th (MonoidAlgebra.single g a) = th₀ a) ∧ (∀ a b, ell (a * b) = th a • ell b + th b • ell a) ∧ ∀ g a, ell (MonoidAlgebra.single g a) = d a + th₀ a • Multiplicative.toAdd (χ g) :=
  _root_.UpperTheory.Reformulated.B.Qh12.ell
end UpperTheory.V.Th.Sp
