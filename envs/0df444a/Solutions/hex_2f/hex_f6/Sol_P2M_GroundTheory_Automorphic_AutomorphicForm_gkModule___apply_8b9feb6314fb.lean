-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:53:20.107608+00:00
-- url     : https://prove2.me/submissions/1a538c80-0c31-43a9-836f-397f341acd1c

import Mathlib
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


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
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (X : (isExpLieAlgebra K n).lieSubalgebra) (v : smoothKZ K n) :
    (gkModule K n).ρ X v = uActionKZ K n (UniversalEnvelopingAlgebra.ι ℝ X) v := rfl
end GroundTheory.Automorphic.AutomorphicForm
