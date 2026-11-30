-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.mat_coe_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:58:39.867396+00:00
-- url     : https://prove2.me/submissions/e3034d8e-c166-4fc5-8102-9bd32018b8ac

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket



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
theorem _root_.solution (X Y : (isExpLieAlgebra K n).lieSubalgebra) :
    mat ((⁅X, Y⁆ : (isExpLieAlgebra K n).lieSubalgebra) : ArchMatrix K n) =
      mat (X : ArchMatrix K n) * mat (Y : ArchMatrix K n) -
        mat (Y : ArchMatrix K n) * mat (X : ArchMatrix K n) := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  rfl
end GroundTheory.Automorphic.AutomorphicForm
