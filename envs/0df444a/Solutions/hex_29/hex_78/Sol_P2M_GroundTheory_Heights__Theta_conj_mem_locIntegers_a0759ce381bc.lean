-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_conj_mem_locIntegers_a0759ce381bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:38.723416+00:00
-- url     : https://prove2.me/submissions/5d1ea8aa-64b6-49b1-902e-367f5c25297f

import Mathlib
import Definitions.hex_5d.hex_76.Def_GroundTheory_AutomorphicForms_HermitianExistence
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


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
theorem _root_.solution {z : v.adicCompletion F ⊗[F] E} (hz : z ∈ locIntegers F E v) :
    conj (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) z ∈ locIntegers F E v := by
  rw [locIntegers, mem_integralClosure_iff] at hz ⊢
  exact hz.map (((conj (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)).toAlgHom).restrictScalars
    (v.adicCompletionIntegers F))
end GroundTheory.Heights₂.Theta
