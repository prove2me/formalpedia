-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2ProductCompleteness.isIrreducible_repW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:35.580527+00:00
-- url     : https://prove2.me/submissions/c9617a42-d893-4ea0-9a2a-94385560f4b6

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c0.hex_1f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2ProductCompleteness_EqSmulOfMemWindowOrbitClosure
import Theorems.hex_d0.hex_96.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_self_mem_orbitClosure
import Theorems.hex_96.hex_96.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_coe_repW_apply
import Theorems.hex_4e.hex_7d.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_coe_repD_apply
import Theorems.hex_28.hex_c2.Thm_GroundTheory_Automorphic_GL2ProductCompleteness_eq_smul_of_mem_window_orbitClosure
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_0b.hex_bb.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_orthogonal
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_89.hex_01.Thm_GroundTheory_Automorphic_UnitaryRep_isInvariant_iff_commute_starProjection
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.GL2ProductCompleteness.coe_repW_apply
attribute [local simp] GroundTheory.Automorphic.GL2ProductCompleteness.coe_repD_apply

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
theorem _root_.solution (hs : Splitting τ ι₁ ι₂ D) (hv : v ∈ D) (hvn : ‖v‖ = 1)
    (hι₁ : Continuous ι₁) : (repW τ ι₁ hι₁ v).IsIrreducible := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvn
  refine ⟨⟨⟨⟨v, self_mem_orbitClosure v⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩,
    fun U' hU' hinv => ?_⟩
  set U : Submodule ℂ V := U'.map (orbitClosure τ ι₁ v).subtype with hU
  have hUc : IsClosed (U : Set V) := by
    have e : (U : Set V) = Subtype.val '' (U' : Set (orbitClosure τ ι₁ v)) := by
      rw [hU, Submodule.map_coe]; rfl
    rw [e]
    exact (isClosed_orbitClosure v).isClosedEmbedding_subtypeVal.isClosedMap _ hU'
  have : CompleteSpace U := hUc.completeSpace_coe
  have hUinv : (τ.compHom ι₁ hι₁).IsInvariant U := by
    rintro a _ ⟨u, hu, rfl⟩
    exact ⟨repW τ ι₁ hι₁ v a u, hinv a u hu, rfl⟩
  have hP := ((τ.compHom ι₁ hι₁).isInvariant_iff_commute_starProjection U).1 hUinv
  have hPv : U.starProjection v ∈ D := hs.inv _ (fun a => (hP a).symm) v hv
  have hPvW : U.starProjection v ∈ orbitClosure τ ι₁ v := by
    obtain ⟨u, -, hu⟩ := U.starProjection_apply_mem v
    rw [← hu]; exact u.2
  obtain ⟨t, ht⟩ : ∃ t : ℂ, U.starProjection v = t • v :=
    ⟨_, eq_smul_of_mem_window_orbitClosure hs hv hvn hPv hPvW⟩
  have htt : t * t = t := by
    have h1 : U.starProjection (U.starProjection v) = U.starProjection v :=
      Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem v)
    rw [ht, map_smul, ht, smul_smul] at h1
    have h2 : (t * t - t) • v = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  have ht01 : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by rw [mul_sub, htt, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases ht01 with rfl | rfl
  ·
    left
    have hvU : v ∈ Uᗮ := (Submodule.starProjection_apply_eq_zero_iff U).1 (by rw [ht, zero_smul])
    have hinvo := hUinv.orthogonal
    have hle : orbitClosure τ ι₁ v ≤ Uᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hinvo a v hvU
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    have h1 : (u : V) ∈ U := ⟨u, hu, rfl⟩
    have h2 : (u : V) ∈ Uᗮ := hle u.2
    have h3 := Submodule.inner_right_of_mem_orthogonal h1 h2
    rw [inner_self_eq_zero] at h3
    exact Subtype.ext h3
  ·
    right
    have hvU : v ∈ U := Submodule.starProjection_eq_self_iff.1 (by rw [ht, one_smul])
    have hle : orbitClosure τ ι₁ v ≤ U := by
      refine Submodule.topologicalClosure_minimal _ ?_ hUc
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hUinv a v hvU
    rw [eq_top_iff]
    intro w _
    obtain ⟨u, hu, hwu⟩ := hle w.2
    have : u = w := Subtype.ext hwu
    rwa [← this]
end GroundTheory.Automorphic.GL2ProductCompleteness
