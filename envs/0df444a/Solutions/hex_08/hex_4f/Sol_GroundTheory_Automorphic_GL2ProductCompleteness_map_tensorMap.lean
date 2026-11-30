-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2ProductCompleteness.map_tensorMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:35:34.382396+00:00
-- url     : https://prove2.me/submissions/b1f7f972-d9d5-4771-a63f-5d5c837bb5fe

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate ComplexStarModule
open Set Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2ProductCompleteness
set_option linter.unusedSectionVars false
variable {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (τ : UnitaryRep G V) (ι₁ : G₁ →* G) (ι₂ : G₂ →* G)
variable (D : Submodule ℂ V) [CompleteSpace D]
variable {τ ι₁ ι₂ D}
variable {v : V}
namespace GroundTheory.Automorphic.GL2ProductCompleteness
theorem _root_.solution (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1) {x : V}
    (hx : x ∈ D) (b : G₂) (w : orbitClosure τ ι₁ v) :
    τ (ι₂ b) (tensorMap τ ι₁ v x w) = tensorMap τ ι₁ v (τ (ι₂ b) x) w := by
  refine (denseRange_combW v).induction_on w (isClosed_eq
    ((τ (ι₂ b)).continuous.comp (tensorMap τ ι₁ v x).continuous)
    (tensorMap τ ι₁ v _).continuous) fun f => ?_
  rw [tensorMap_combW hs hv hvn hx, tensorMap_combW hs hv hvn (hs.mem₂ b hx), comb_apply,
    comb_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [map_smul, ← UnitaryRep.map_mul_apply, ← UnitaryRep.map_mul_apply, hs.comm]
end GroundTheory.Automorphic.GL2ProductCompleteness
