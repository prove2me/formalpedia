-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.uAction_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:26:17.581116+00:00
-- url     : https://prove2.me/submissions/4ac55b82-842e-4cab-8764-bbde2247f1be

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
import Theorems.hex_f2.hex_ba.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_wordSum
import Theorems.hex_fc.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_listOp
import Theorems.hex_8d.hex_41.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_cons
import Theorems.hex_67.hex_c0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordSum_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {V : Submodule ℂ (CuspL2 μ)} (hVc : IsClosed (V : Set (CuspL2 μ)))
    (hV : (cuspRepT μ).IsInvariant V) (u : UEnv K n) (v : (isExpLieAlgebra K n).smoothVectors (archRepT μ))
    (hv : (v : CuspL2 μ) ∈ V) : ((isExpLieAlgebra K n).uAction (archRepT μ) u v : CuspL2 μ) ∈ V := by
  obtain ⟨L, hL⟩ := (isExpLieAlgebra K n).exists_wordSum (archRepT μ) u
  rw [hL]
  clear hL
  have hlist : ∀ l : List (archLie K n), (isExpLieAlgebra K n).listOp (archRepT μ) l v ∈ V := by
    intro l
    induction l with
    | nil => exact hv
    | cons X l ih =>
      rw [IsExpLieAlgebra.listOp_cons]
      exact derivOp_mem μ hVc hV ih ((isExpLieAlgebra K n).isSmoothVector_listOp (archRepT μ) v.2 l) X
  induction L with
  | nil => exact V.zero_mem
  | cons p L ih =>
    rw [IsExpLieAlgebra.wordSum_cons]
    exact V.add_mem (V.smul_mem _ (hlist p.2)) ih
end GroundTheory.Automorphic.CuspidalSpectrum
