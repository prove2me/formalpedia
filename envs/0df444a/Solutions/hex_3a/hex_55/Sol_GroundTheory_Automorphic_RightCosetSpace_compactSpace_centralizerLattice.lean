-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.compactSpace_centralizerLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:24.955658+00:00
-- url     : https://prove2.me/submissions/ff8f6ae6-a2e4-4752-ad36-fbe27927899f

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Theorems.hex_53.hex_6b.Thm_GroundTheory_Automorphic_RightCosetSpace_mem_centralizerLattice
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_9e.hex_7a.Thm_GroundTheory_Automorphic_RightCosetSpace_finite_setOf_mem_of_isCompact
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_5d.hex_cf.Thm_P2M_GroundTheory_Automorphic_RightCosetSpace_mem_smul_set_iff__83e27deb45aa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply



set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution [CompactSpace (RightCosetSpace Γ)] (γ : Γ) :
    CompactSpace (RightCosetSpace (centralizerLattice Γ (γ : G))) := by
  classical
  obtain ⟨C, hC, hCcov⟩ := exists_isCompact_subset_mk_image (Γ := Γ) isCompact_univ
  set K₀ : Set G := (fun c => c * γ * c⁻¹) '' C with hK₀
  have hK₀c : IsCompact K₀ := hC.image (by fun_prop)
  have hT : {t : Γ | (t : G) ∈ K₀}.Finite := finite_setOf_mem_of_isCompact Γ hK₀c
  let dd : Γ → Γ := fun t =>
    if h : ∃ d : Γ, d⁻¹ * γ * d = t then h.choose else 1
  have hdd : ∀ t : Γ, (∃ d : Γ, d⁻¹ * γ * d = t) → (dd t)⁻¹ * γ * dd t = t := by
    intro t h
    simp only [dd, dif_pos h]
    exact h.choose_spec
  set K : Set G := ⋃ t ∈ {t : Γ | (t : G) ∈ K₀}, ((dd t : Γ) : G) • C with hK
  have hKc : IsCompact K := hT.isCompact_biUnion fun t _ => hC.smul _
  set K' : Set (Subgroup.centralizer {(γ : G)}) := Subtype.val ⁻¹' K
  have hK'c : IsCompact K' :=
    (isClosed_centralizer (γ : G)).isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  refine ⟨?_⟩
  have hcov : mk (centralizerLattice Γ (γ : G)) '' K' = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨h, rfl⟩ := mk_surjective _ y
    obtain ⟨c, hcC, hc⟩ := hCcov (mem_univ (mk Γ (h : G)))
    obtain ⟨η, hη⟩ := mk_eq_mk_iff.1 hc

    change (η : G) * h = c at hη
    have hhγ : (h : G)⁻¹ * γ * h = γ := mem_centralizer_singleton_iff.1 h.2
    set t : Γ := η * γ * η⁻¹ with ht
    have htK : (t : G) ∈ K₀ := by
      refine ⟨c, hcC, ?_⟩
      rw [ht, ← hη]
      push_cast
      calc (η : G) * h * γ * ((η : G) * h)⁻¹
          = (η : G) * ((h : G) * γ * (h : G)⁻¹) * (η : G)⁻¹ := by group
        _ = (η : G) * γ * (η : G)⁻¹ := by
          congr 2
          calc (h : G) * γ * (h : G)⁻¹ = (h : G) * ((h : G)⁻¹ * γ * h) * (h : G)⁻¹ := by
                rw [hhγ]
            _ = γ := by group
    have hd := hdd t ⟨η⁻¹, by rw [ht, inv_inv]⟩
    set d := dd t

    have hdG : ((d : G))⁻¹ * γ * d = (η : G) * γ * (η : G)⁻¹ := by
      have := congrArg Subtype.val hd
      push_cast at this
      rw [this, ht]
      push_cast
      rfl
    have hεZ : ((η : G)⁻¹ * (d : G)⁻¹) ∈ Subgroup.centralizer {(γ : G)} := by
      rw [mem_centralizer_singleton_iff]
      calc ((η : G)⁻¹ * (d : G)⁻¹)⁻¹ * γ * ((η : G)⁻¹ * (d : G)⁻¹)
          = (d : G) * (((d : G))⁻¹ * γ * d) * (d : G)⁻¹ := by
            rw [hdG]; group
        _ = γ := by group
    set ε : Subgroup.centralizer {(γ : G)} := ⟨_, hεZ⟩
    have hεΓ : ε ∈ centralizerLattice Γ (γ : G) := by
      rw [mem_centralizerLattice]
      exact Γ.mul_mem (Γ.inv_mem η.2) (Γ.inv_mem d.2)
    refine ⟨(⟨ε, hεΓ⟩ : centralizerLattice Γ (γ : G))⁻¹ • h, ?_, ?_⟩
    ·
      change (ε : G)⁻¹ * h ∈ K
      rw [hK]
      refine mem_iUnion₂.2 ⟨t, htK, ?_⟩
      rw [mem_smul_set_iff']
      convert hcC using 1
      rw [← hη]
      change (d : G)⁻¹ * (((η : G)⁻¹ * (d : G)⁻¹)⁻¹ * h) = (η : G) * h
      group
    · exact mk_smul _ _
  rw [← hcov]
  exact hK'c.image (continuous_mk _)
end GroundTheory.Automorphic.RightCosetSpace
