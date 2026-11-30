-- Prove2me | Definitions.hex_01.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormProd
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:35:06.080599+00:00
-- url     : https://prove2.me/theorems/01415781-585a-5b84-a929-74c3ed74f078
-- title:
--   Norm Prod
-- statement:
--   Definitions and structural lemmas for Norm Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/NormProd.lean

import Definitions.hex_6b.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_NormAlmostAll
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial NumberField IsDedekindDomain
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.D
section SlopeTestRemainingChoices
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
def phi (σ : R ≃ₐ[k] R) (q : ℕ) : R ⊗[k] R →ₐ[R] (Fin q → R) :=
  Algebra.TensorProduct.lift (Algebra.ofId R (Fin q → R))
    (Pi.algHom k _ fun j : Fin q => ((σ ^ (j : ℕ) : R ≃ₐ[k] R) : R →ₐ[k] R)) fun _ _ => Commute.all _ _
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.D


