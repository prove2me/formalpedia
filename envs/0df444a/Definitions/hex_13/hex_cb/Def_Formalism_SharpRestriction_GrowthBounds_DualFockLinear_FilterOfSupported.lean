-- Prove2me | Definitions.hex_13.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:31:24.183293+00:00
-- url     : https://prove2.me/theorems/13cb06e3-85a3-5f5c-a2ae-d50d1763cd00
-- title:
--   Filter Of Supported
-- statement:
--   Definitions and structural lemmas for Filter Of Supported, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FilterOfSupported.lean

import Definitions.hex_42.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBStepOfRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
section Slice
variable {K : Type} [Field K] {S τ : Type} [DecidableEq S] (A : Finset S)
def slice (γ : MvPolynomial (S × τ) K →ₗ[K] K) : MvPolynomial (S × τ) K →ₗ[K] MvPolynomial (S × τ) K :=
  (MvPolynomial.basisMonomials (S × τ) K).constr K
    (fun e => γ (monomial (e.filter fun v : S × τ => v.1 ∉ A) 1) • monomial (e.filter fun v : S × τ => v.1 ∈ A) 1)
end Slice
section Tensor
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Type} [Fintype S] [DecidableEq S] {k n : ℕ}
end Tensor
end Formalism.MainNotions.TestSideCounting


