-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.interTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:25.881438+00:00
-- url     : https://prove2.me/submissions/e0dd5c8e-240f-41c5-9772-625a488004ba

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatInterTwist := by
  intro ℓ _ G _ OC _ _ actO r S S' Y χ i hY g
  show Y.map (actO g) * ((((χ g) ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • S'.Mx g)
    = ((((χ g) ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • S.Mx g) * Y
  rw [Matrix.mul_smul, Matrix.smul_mul, hY g]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
