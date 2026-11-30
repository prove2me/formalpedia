-- Prove2me | solution 1 for MassDataMassesW.stabFinite_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:41.879112+00:00
-- url     : https://prove2.me/submissions/915faad8-f97d-4270-ac7f-23ede713cd66

import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_26.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StabFiniteOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_08.Thm_MassDataMassesW_discHF_setting
import Theorems.hex_12.hex_d1.Thm_MassDataMassesW_haMap_stabT
import Theorems.hex_d1.hex_69.Thm_MassDataMassesW_prjF_map_ratOf
import Theorems.hex_f7.hex_8d.Thm_MassDataMassesW_prjF_val
import Theorems.hex_22.hex_d1.Thm_MassDataMassesW_splitIso_holds
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution (hH : HinfCompact) (hK : KCompactOpen) : StabFinite := by
  intro D X u x
  obtain ⟨e, he⟩ := splitIso_holds X.B.I.cm.sig X.B.I.J
  have hcK := (hK X).1
  have hcI : IsCompact ((Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Set (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J))) := by
    haveI := hH X u
    exact isCompact_iff_compactSpace.2 this
  have homogComponent_comm_second_action : IsCompact ((fun k => (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) * k *
      (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)⁻¹) '' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))) :=
    hcK.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hcK3 : IsCompact (e ⁻¹' ((Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Set (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)) ×ˢ
        ((fun k => (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) * k *
          (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)⁻¹) '' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))))) :=
    e.toHomeomorph.isCompact_preimage.2 (hcI.prod homogComponent_comm_second_action)
  haveI hdisc : DiscreteTopology ↥(show Subgroup (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) from
      HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) := discHF_setting X
  have pullback_fin_relation : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G)
      [DiscreteTopology Γ] (K : Set G), IsCompact K → Finite ↥((Subtype.val : Γ → G) ⁻¹' K) := by
    intro G _ _ _ Γ _ K hK
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ))
    have h1U : (1 : G) ∈ U := by
      have h0 : (1 : Γ) ∈ (Subtype.val : Γ → G) ⁻¹' U := by rw [hUeq]; exact Set.mem_singleton 1
      exact h0
    have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
    have hpre : (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' U ∈ nhds ((1 : G), (1 : G)) := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hU.mem_nhds h1U
    obtain ⟨V1, hV1, V2, hV2, hVV⟩ := mem_nhds_prod_iff.1 hpre
    have hV1m : (1 : G) ∈ interior (V1 ∩ V2) := mem_interior_iff_mem_nhds.2 (Filter.inter_mem hV1 hV2)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : K => (fun y => (k : G)⁻¹ * y) ⁻¹' interior (V1 ∩ V2))
      (fun k => isOpen_interior.preimage (continuous_const.mul continuous_id)) (by
        intro y hy
        exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, by rw [Set.mem_preimage, inv_mul_cancel]; exact hV1m⟩)
    have hch : ∀ s : ↥((Subtype.val : Γ → G) ⁻¹' K), ∃ i : t,
        ((((i : K) : G))⁻¹ * ((s : Γ) : G)) ∈ interior (V1 ∩ V2) := by
      intro s
      obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.1 (ht s.2)
      exact ⟨⟨i, hi⟩, hs⟩
    choose f hf using hch
    refine Finite.of_injective f (fun s1 s2 h => ?_)
    have a1 := hf s1
    have a2 := hf s2
    rw [h] at a1
    have hmem : ((((f s2 : K) : G))⁻¹ * ((s1 : Γ) : G), (((f s2 : K) : G))⁻¹ * ((s2 : Γ) : G)) ∈ V1 ×ˢ V2 :=
      ⟨(interior_subset a1).1, (interior_subset a2).2⟩
    have hU' : ((((f s2 : K) : G))⁻¹ * ((s1 : Γ) : G))⁻¹ * ((((f s2 : K) : G))⁻¹ * ((s2 : Γ) : G)) ∈ U :=
      hVV hmem
    rw [show ((((f s2 : K) : G))⁻¹ * ((s1 : Γ) : G))⁻¹ * ((((f s2 : K) : G))⁻¹ * ((s2 : Γ) : G)) =
      ((s1 : Γ) : G)⁻¹ * ((s2 : Γ) : G) by group] at hU'
    have e1 : ((s1 : Γ)⁻¹ * (s2 : Γ) : Γ) ∈ (Subtype.val : Γ → G) ⁻¹' U := hU'
    rw [hUeq, Set.mem_singleton_iff, inv_mul_eq_one] at e1
    exact Subtype.ext e1
  haveI := pullback_fin_relation _ (show Subgroup (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) from
    HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) _ hcK3
  have hsurj : ∀ t : ↥(GamH X u ⊓ (KH X u).map (MulAut.conj x).toMonoidHom),
      ∃ γ : Hsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u),
        γ ∈ ratOf (K := Hsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) ∧
          prjF X.B.I.cm.sig X.B.I.J (frameOf X u) γ = t := by
    intro t
    have ht : (t : Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) ∈
        (ratOf (K := Hsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))).map
          (prjF X.B.I.cm.sig X.B.I.J (frameOf X u)) := by
      rw [prjF_map_ratOf]
      exact t.2.1
    obtain ⟨γ, hγ, hγt⟩ := Subgroup.mem_map.1 ht
    exact ⟨γ, hγ, hγt⟩
  choose γ hγ hγt using hsurj
  refine Finite.of_injective (fun t => (⟨⟨(γ t : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J),
    Subgroup.mem_comap.1 (hγ t)⟩, ?_⟩ : ((↑) ⁻¹' (e ⁻¹' ((Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) :
      Set (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J)) ×ˢ
        ((fun k => (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) * k *
          (x : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)⁻¹) '' (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))))) :
      Set ↥(show Subgroup (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) from HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)))) ?_
  · simp only [Set.mem_preimage]
    rw [he]
    refine ⟨?_, ?_⟩
    · exact haMap_stabT X.B.I.cm.sig X.B.I.J (fstA X.B.I.F) (tupH (frameOf X u)) (γ t) (γ t).2
    · show (splitA X.B.I.cm.sig X.B.I.J (γ t : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)).2 ∈
        (_ : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))
      rw [← prjF_val, hγt t]
      obtain ⟨k, hk, hkt⟩ := Subgroup.mem_map.1 t.2.2
      rw [← hkt]
      refine ⟨(k : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J), Subgroup.mem_subgroupOf.1 hk, ?_⟩
      simp [MulAut.conj_apply]
  · intro t1 t2 h
    have h1 : (γ t1 : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) = γ t2 := by
      have h0 := congrArg (fun z => z.1.1) h
      simpa using h0
    have h2 : γ t1 = γ t2 := Subtype.ext h1
    apply Subtype.ext
    rw [← hγt t1, ← hγt t2, h2]
end MassDataMassesW
