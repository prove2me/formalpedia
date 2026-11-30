-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.isCompact_archCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:04:46.45905+00:00
-- url     : https://prove2.me/submissions/36c8befe-4fa8-4ddd-a824-5fc1b6e3e730

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Theorems.hex_18.hex_f4.Thm_GroundTheory_Automorphic_AutomorphicForm_archCompact_eq_image
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution : IsCompact (archCompact K n : Set (archGroup K n)) := by
  rw [archCompact_eq_image]
  exact isCompact_maxCompact.image ((archEquiv K n).continuous.comp
    (continuous_fst.comp (AdelicGLn.prodEquiv K n).continuous))
end GroundTheory.Automorphic.AutomorphicForm
