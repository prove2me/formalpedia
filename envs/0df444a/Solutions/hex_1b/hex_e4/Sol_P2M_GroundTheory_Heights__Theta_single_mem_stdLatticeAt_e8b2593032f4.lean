-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_single_mem_stdLatticeAt_e8b2593032f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:12.494076+00:00
-- url     : https://prove2.me/submissions/8038d8d5-470d-4e99-988f-2f5159e43251

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {M : ℕ} (i : Fin M) :
    Pi.single i 1 ∈ stdLatticeAt (E := E) v M := by
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]; exact one_mem _
  · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
end GroundTheory.Heights₂.Theta
