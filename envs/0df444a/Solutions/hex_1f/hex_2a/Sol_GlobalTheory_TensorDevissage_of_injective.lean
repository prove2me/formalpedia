-- Prove2me | solution 1 for GlobalTheory.TensorDevissage.of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:58.677658+00:00
-- url     : https://prove2.me/submissions/d77358b0-584c-4c49-8b82-9b06dc6a6ee5

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
import Theorems.hex_a3.hex_f8.Thm_GlobalTheory_TensorDevissage_comm_sq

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
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)
namespace GlobalTheory.TensorDevissage
theorem _root_.solution [Module.Flat ℤ A] {L L' : Type} [AddCommGroup L] [AddCommGroup L']
    (g : L →ₗ[ℤ] L') (hg : Function.Injective g) (h' : JointInj φ L') : JointInj φ L := by
  intro h hh
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := A) g hg
  rw [map_zero]
  exact h' _ fun i => by rw [comm_sq, hh i, map_zero]
end GlobalTheory.TensorDevissage
