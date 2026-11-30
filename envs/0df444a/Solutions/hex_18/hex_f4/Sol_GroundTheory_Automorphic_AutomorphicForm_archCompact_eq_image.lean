-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archCompact_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:45.885792+00:00
-- url     : https://prove2.me/submissions/df392548-1d93-4c1c-bfe2-d2c87bb2e1fd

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
import Theorems.hex_bf.hex_6f.Thm_GroundTheory_Automorphic_AutomorphicForm_archPart_infEmb
import Theorems.hex_ee.hex_9b.Thm_GroundTheory_Automorphic_AutomorphicForm_archPart_mem_archCompact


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
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution :
    (archCompact K n : Set (archGroup K n)) =
      archPart '' (maxCompact (K := K) (n := n) : Set (AdelicGLn.AdelicGL K n)) := by
  ext a
  constructor
  · intro ha
    exact ⟨infEmb K n a, ha, archPart_infEmb a⟩
  · rintro ⟨k, hk, rfl⟩
    exact archPart_mem_archCompact hk
end GroundTheory.Automorphic.AutomorphicForm
