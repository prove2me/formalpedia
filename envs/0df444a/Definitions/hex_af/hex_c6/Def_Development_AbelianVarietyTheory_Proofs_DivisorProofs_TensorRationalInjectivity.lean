-- Prove2me | Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:52:41.216823+00:00
-- url     : https://prove2.me/theorems/afc6350c-f932-5571-8c87-18efc75d7257
-- title:
--   Tensor Rational Injectivity
-- statement:
--   Definitions and structural lemmas for Tensor Rational Injectivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorRationalInjectivity.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
def JointInj (φ : ∀ i, A →+* B i) (L : Type) [AddCommGroup L] : Prop :=
  ∀ h : A ⊗[ℤ] L, (∀ i, LinearMap.rTensor L (φ i).toAddMonoidHom.toIntLinearMap h = 0) → h = 0
variable (φ : ∀ i, A →+* B i)
end GlobalTheory.TensorDevissage
namespace GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)
end GlobalTheory.TensorDevissage
namespace GlobalTheory
end GlobalTheory


