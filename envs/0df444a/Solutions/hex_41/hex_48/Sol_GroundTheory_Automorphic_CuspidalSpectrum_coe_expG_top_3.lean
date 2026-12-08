-- Prove2me | solution 3 for GroundTheory.Automorphic.CuspidalSpectrum.coe_expG_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:57.491723+00:00
-- url     : https://prove2.me/submissions/d4955b0e-0f2f-4c9a-ac18-a9e07c25508c

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (Y : ArchMatrix K n) :
    ((((isExpLieAlgebra K n).expG ⟨Y, Submodule.mem_top⟩ : archGroup K n) : (ArchMatrix K n)ˣ) :
      ArchMatrix K n) = NormedSpace.exp Y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold ArchMatrix; try unfold NormedSpace.exp; first | rfl | simp_all | ring | omega | grind | aesop)
