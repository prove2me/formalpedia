-- Prove2me | solution 1 for P2M_GlobalTheory_UStab__U_val_ae6446f230fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:55.53544+00:00
-- url     : https://prove2.me/submissions/fd398f5b-d640-4f39-8ff8-ba90a70a66ae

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
    σ (u : R) = (σU σ hm hi u : R) := rfl
end GlobalTheory.UStab
