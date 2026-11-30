-- Prove2me | Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:26.226801+00:00
-- url     : https://prove2.me/theorems/aa4b8a0e-c6c9-53a7-a62e-1988ee29d09f
-- title:
--   Sub YGen Coef Hom
-- statement:
--   Definitions and structural lemmas for Sub YGen Coef Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
section MAH
variable {R S1 S2 σ : Type} [CommRing R] [CommRing S1] [CommRing S2] [Algebra R S1] [Algebra R S2]
end MAH
section Coef
variable {A : Type} [CommRing A] {r : ℕ} {σ : Type}
def CoefHom (μ : Fin r → ℕ) (h : MvPolynomial σ (MvPolynomial (Fin r × Fin r) A)) : Prop :=
  ∀ u, IsWeightedHomogeneous (colW r r) (coeff u h) μ
end Coef
end Formalism.MainNotions.flipOneThree.Pf.QB
end


