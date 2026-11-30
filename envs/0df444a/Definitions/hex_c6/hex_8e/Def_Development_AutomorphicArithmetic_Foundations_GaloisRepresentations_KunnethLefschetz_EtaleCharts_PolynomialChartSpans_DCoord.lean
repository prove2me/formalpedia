-- Prove2me | Definitions.hex_c6.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DCoord
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_DCoord
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:03.811519+00:00
-- url     : https://prove2.me/theorems/c68e6c1c-9f37-498c-a513-8195b4559ab4
-- title:
--   DCoord
-- statement:
--   Definitions and structural lemmas for DCoord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/DCoord.lean

import Mathlib
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry UpperTheory.Gal.DifferentialFormSections
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz.G
section Alg
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {D : ℕ}
def shear (u : Fin D → B) : MvPolynomial (Fin D) B ≃ₐ[B] MvPolynomial (Fin D) B :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun k => MvPolynomial.X k - MvPolynomial.C (u k))
    (MvPolynomial.aeval fun k => MvPolynomial.X k + MvPolynomial.C (u k))
    (by ext k; simp) (by ext k; simp)
end Alg
section Geo
variable {R : Type} [CommRing R]
end Geo
end UpperTheory.Gal.KunnethLefschetz.G


