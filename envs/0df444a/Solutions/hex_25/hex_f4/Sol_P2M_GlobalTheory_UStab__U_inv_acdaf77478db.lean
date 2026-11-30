-- Prove2me | solution 1 for P2M_GlobalTheory_UStab__U_inv_acdaf77478db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:45.343845+00:00
-- url     : https://prove2.me/submissions/7ee9ffde-645e-4271-ad25-da2bd25f0a0f

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
variable {R : Type} [Ring R] (σ : R →+ R)
namespace GlobalTheory.UStab
theorem _root_.solution (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u : Rˣ) :
    σU σ hm hi u⁻¹ = (σU σ hm hi u)⁻¹ := by
  ext; rfl
end GlobalTheory.UStab
