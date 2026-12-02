-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_mem_stdLatticeAt_44d81fc91dd2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:25:15.855914+00:00
-- url     : https://prove2.me/submissions/b4532343-df9d-47a3-bce4-124cc212866d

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
theorem _root_.solution {M : ℕ} {x : Fin M → v.adicCompletion F ⊗[F] E} :
    x ∈ stdLatticeAt v M ↔ ∀ i, x i ∈ locIntegers F E v := Iff.rfl
end GroundTheory.Heights₂.Theta
