-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.locHeight_infAt_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:38.038525+00:00
-- url     : https://prove2.me/submissions/4c22861d-b210-4907-b2dd-6fad50f3b161

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_53.hex_fd.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_finprod_locHeight
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight
import Theorems.hex_6b.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_prod_locHeight
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) (w : InfinitePlace K) :
    AutomorphicForm.locHeight (Reduction.infAt w g) ≤ AutomorphicForm.height g := by
  unfold AutomorphicForm.height
  have h1 : ∀ w' ∈ (Finset.univ : Finset (InfinitePlace K)),
      1 ≤ AutomorphicForm.locHeight (Reduction.infAt w' g) ^ w'.mult :=
    fun w' _ => one_le_pow₀ (AutomorphicForm.one_le_locHeight _)
  have hmult : w.mult ≠ 0 := by unfold InfinitePlace.mult; split_ifs <;> norm_num
  calc AutomorphicForm.locHeight (Reduction.infAt w g)
      ≤ AutomorphicForm.locHeight (Reduction.infAt w g) ^ w.mult :=
        le_self_pow₀ (AutomorphicForm.one_le_locHeight _) hmult
    _ ≤ ∏ w' : InfinitePlace K, AutomorphicForm.locHeight (Reduction.infAt w' g) ^ w'.mult := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
        exact le_mul_of_one_le_right (zero_le_one.trans (h1 w (Finset.mem_univ w)))
          (Finset.one_le_prod fun w' hw' => h1 w' (Finset.mem_of_mem_erase hw'))
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (AutomorphicForm.one_le_prod_locHeight g))
          (AutomorphicForm.one_le_finprod_locHeight g)
end GroundTheory.Automorphic.GJGlobal
