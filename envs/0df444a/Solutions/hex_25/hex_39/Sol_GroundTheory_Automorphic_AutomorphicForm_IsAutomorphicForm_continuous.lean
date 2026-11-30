-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.IsAutomorphicForm.continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:11.176496+00:00
-- url     : https://prove2.me/submissions/8d425920-ba4b-480a-93cc-d6664d34da96

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Theorems.hex_64.hex_9d.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_of_isSmooth_of_isKFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
namespace IsAutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ) :
    Continuous φ :=
  continuous_of_isSmooth_of_isKFinite hφ.isSmooth hφ.isKFinite
end IsAutomorphicForm
end GroundTheory.Automorphic.AutomorphicForm
