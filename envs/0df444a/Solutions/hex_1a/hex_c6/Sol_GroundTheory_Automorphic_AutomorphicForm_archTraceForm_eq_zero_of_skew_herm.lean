-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archTraceForm_eq_zero_of_skew_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:21.53125+00:00
-- url     : https://prove2.me/submissions/39a6238f-56a4-4397-8cff-242d86ca60ea

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_88.hex_90.Thm_GroundTheory_Automorphic_AutomorphicForm_mixedTraceL_star
import Theorems.hex_81.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_archTraceForm_apply
import Theorems.hex_5c.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archSkew
import Theorems.hex_ee.hex_aa.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archHerm
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {X Y : (isExpLieAlgebra K n).lieSubalgebra}
    (hX : X ∈ archSkew K n) (hY : Y ∈ archHerm K n) : archTraceForm K n X Y = 0 := by
  rw [mem_archSkew] at hX
  rw [mem_archHerm] at hY
  rw [archTraceForm_apply]
  set z := trace (mat (X : ArchMatrix K n) * mat (Y : ArchMatrix K n))
  have hz : star z = -z := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX, hY, Matrix.mul_neg, trace_neg,
      trace_mul_comm]
  have h1 : mixedTraceL K (star z) = mixedTraceL K z := mixedTraceL_star z
  rw [hz, map_neg] at h1
  linarith
end GroundTheory.Automorphic.AutomorphicForm
