-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.chiL_eq_psiG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:43:12.222372+00:00
-- url     : https://prove2.me/submissions/4c471d3a-8f4c-4ff7-bd4e-7ced86d983c7

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeviColsPf
import Definitions.hex_07.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PhaseAtPf
import Theorems.hex_d4.hex_78.Thm_Formalism_L2_SG_NormCut_res_of_Z_delta
import Theorems.hex_15.hex_f4.Thm_Formalism_L2_SG_NormCut_bwc_ew
import Theorems.hex_c9.hex_81.Thm_Formalism_L2_SG_NormCut_unitriangular_reduction_of_mem_level
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_5a.Thm_Formalism_L2_SG_NormCut_resT_of_mem
import Theorems.hex_50.hex_1f.Thm_Formalism_L2_SG_Pf_reference_frame_congruences
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_e6.hex_56.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mb_Q
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
namespace Formalism.L2.SG.NormCut
section NCongS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end NCongS
section K2iff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
private theorem leviM_apply_of_le_of_mem_K2 {x : X.B.I.Gf} (hk : x ∈ X.K2) (v : TR.Pl) :
    ∀ i j : Fin D.R.k, j ≤ i → leviM TR x v i j = if i = j then 1 else 0 := by
  obtain ⟨_, _, _, hc3⟩ := hk
  obtain ⟨_, _, hbe, hbb⟩ := Formalism.L2.SG.Pf.reference_frame_congruences (X := X)
  intro i j hji
  have hZ : ZMod' X.B.I X.B.g
      (hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) - if i = j then X.ew else 0) := by
    have e : X.B.I.fmat x *ᵥ X.bw j = X.bw j + (X.B.I.fmat x - 1) *ᵥ X.bw j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [e, hA_add_right]
    have h1 := X.bw_dual i j
    have hsub : Set.range X.e0 ∪ X.bw '' {l | l.1 < j.1} ⊆ Set.range X.e0 ∪ X.bw '' {l | l.1 < i.1} :=
      Set.union_subset_union_right _ (Set.image_mono
        (fun l (hl : l.1 < j.1) => lt_of_lt_of_le hl (Fin.le_iff_val_le_val.mp hji)))
    have hmono : Mo X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {l | l.1 < j.1}) ≤
        Mo X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {l | l.1 < i.1}) := by
      apply Mo_mono
      exact hsub
    have hle : Mo X.B.I X.B.g (Set.range X.e0 ∪ X.bw '' {l | l.1 < i.1}) ≤ Qs X.B.I X.B.g (X.bwd i) := by
      apply Mb_Q <;> first | exact fun l => (X.vectorsInLattice.2.2 l).2 | exact hbe | exact hbb
    have h2 : ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) ((X.B.I.fmat x - 1) *ᵥ X.bw j)) :=
      hle (hmono (hc3 j))
    have h3 := Z_add X.B.I X.B.g h1 h2
    convert h3 using 1
    ring
  obtain ⟨t, ht, hct⟩ := hZ
  have hint : hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) ∈ IntAf X.B.I.F X.B.I.E := by
    have e : hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) =
        (if i = j then X.ew else 0) + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * t := by
      rw [← hct]
      ring
    rw [e]
    refine add_mem ?_ (mul_mem (natCast_mem _ _) ht)
    split_ifs
    · exact X.ew_int
    · exact zero_mem _
  show resT TR v (hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j)) = _
  unfold resT
  rw [dif_pos hint]
  exact res_of_Z_delta TR v hint (i = j) ⟨t, ht, hct⟩
private theorem coe_levi_eq_leviM_of_mem_K2 {x : X.B.I.Gf} (hk : x ∈ X.K2) (v : TR.Pl) :
    ((levi TR x v : GL (Fin D.R.k) (TR.Fq v)) : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v)) =
      leviM TR x v := by
  have hent := leviM_apply_of_le_of_mem_K2 TR hk v
  have hup : (leviM TR x v).BlockTriangular id := fun i j hij => by
    rw [hent i j hij.le, if_neg (ne_of_gt (show j < i from hij))]
  have hdet : (leviM TR x v).det = 1 := by
    rw [Matrix.det_of_upperTriangular hup]
    exact Finset.prod_eq_one (fun i _ => by rw [hent i i le_rfl, if_pos rfl])
  have hunit : IsUnit (leviM TR x v).det := by
    rw [hdet]
    exact isUnit_one
  simp only [levi, dif_pos hunit]
  rfl
end K2iff
section ChiL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
end ChiL
section PhaseAtPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X) {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
end PhaseAtPf
end Formalism.L2.SG.NormCut
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution {x : X.B.I.Gf} (hx : Good X x) (hk : x ∈ X.K2) : chiL X x = psiG TR (levi TR x) := by
  have hK : x ∈ X.B.I.Kset := hk.1
  have hint : ∀ i j : Fin D.R.k, hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw j) ∈ IntAf X.B.I.F X.B.I.E :=
    fun i j => hA_int X.B.I (X.vectorsInLattice.2.2 i).2 (K_mv X.B.I hK (X.vectorsInLattice.2.2 j).1)
  set C : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := ∑ i : Fin D.R.k,
    if h : i.1 + 1 < D.R.k then hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw ⟨i.1 + 1, h⟩) else 0 with hC
  have hCint : C ∈ IntAf X.B.I.F X.B.I.E := by
    refine sum_mem (fun i _ => ?_)
    split_ifs
    · exact hint _ _
    · exact zero_mem _
  have hCew : C = X.ew * C := by
    rw [hC, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · exact bwc_ew x i ⟨i.1 + 1, h⟩
    · simp

  have hsum : ∀ v, TR.res v ⟨C, hCint⟩ = ∑ i : Fin D.R.k,
      (if h : i.1 + 1 < D.R.k then TR.res v ⟨_, hint i ⟨i.1 + 1, h⟩⟩ else 0) := by
    intro v
    have e : (⟨C, hCint⟩ : ↥(IntAf X.B.I.F X.B.I.E)) = ∑ i : Fin D.R.k,
        (if h : i.1 + 1 < D.R.k then (⟨_, hint i ⟨i.1 + 1, h⟩⟩ : ↥(IntAf X.B.I.F X.B.I.E)) else 0) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show C = _
      rw [hC]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> rfl
    rw [e, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  have hinner : ∀ (v : TR.Pl) (M : Matrix (Fin D.R.k) (Fin D.R.k) (TR.Fq v)) (i : Fin D.R.k),
      (∑ j : Fin D.R.k, if (j : ℕ) = (i : ℕ) + 1 then M i j else 0) =
        if h : i.1 + 1 < D.R.k then M i ⟨i.1 + 1, h⟩ else 0 := by
    intro v M i
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro hj'
        exact hj (Fin.ext hj')
      · simp
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]
      intro hj'
      have := j.2
      omega
  have hfac : ∀ v, Formalism.L2.SG.GGMirabolic.psiNat (TR.psi0 v) (levi TR x v) =
      TR.psi0 v (TR.res v ⟨C, hCint⟩) := by
    intro v
    unfold Formalism.L2.SG.GGMirabolic.psiNat
    rw [if_pos (unitriangular_reduction_of_mem_level TR hx hk v)]
    unfold Formalism.L2.SG.GGMirabolic.psiU
    rw [coe_levi_eq_leviM_of_mem_K2 TR hk v, hsum v]
    congr 1
    unfold Formalism.L2.SG.GGMirabolic.superdiag
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hinner v]
    split_ifs with h
    · show resT TR v (hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw ⟨i.1 + 1, h⟩)) = _
      exact resT_of_mem TR v (hint i ⟨i.1 + 1, h⟩)
    · rfl
  unfold psiG
  simp only [hfac]
  rw [TR.psi_eq ⟨C, hCint⟩ hCew]
  rfl
end Formalism.L2.SG.NormCut
