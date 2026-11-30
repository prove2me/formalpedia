-- Prove2me | solution 1 for GlobalTheory.BesselCompare.closure_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:15.888344+00:00
-- url     : https://prove2.me/submissions/adc3dec3-034e-430a-8238-2f3e2c13f09d

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.BesselCompare
theorem _root_.solution (B : HSp D) {ρ : ℕ} (e : Fin ρ → B.V) (n : GA D B) (hn : n ∈ Subgroup.closure (NS B e)) :
    (∀ s ∈ spanA B e, (mt B n).mulVec s ∈ spanA B e) ∧
      ∀ x : B.V, (∀ i, B.hD x (e i) = 0) → actV B n x - vecA B x ∈ spanA B e := by
  have hmem : ∀ c : Fin ρ → AE D, ∑ l, c l • vecA B (e l) ∈ spanA B e := fun c =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hgen : ∀ l, vecA B (e l) ∈ spanA B e := fun l => Submodule.subset_span ⟨l, rfl⟩
  have ext : ∀ M : Matrix (Fin B.rank) (Fin B.rank) (AE D), (∀ l, M.mulVec (vecA B (e l)) ∈ spanA B e) →
      ∀ s ∈ spanA B e, M.mulVec s ∈ spanA B e := by
    intro M hM s hs
    have : spanA B e ≤ (spanA B e).comap M.mulVecLin := Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hM l)
    exact this hs
  induction hn using Subgroup.closure_induction'' with
  | one => exact ⟨fun s hs => by rwa [mt_one, Matrix.one_mulVec], fun x _ => by simp [actV, mt_one]⟩
  | mem g hg =>
    refine ⟨ext _ fun l => ?_, fun x hx => ?_⟩
    · obtain ⟨c, -, h⟩ := hg.1 l
      have h' : (mt B g).mulVec (vecA B (e l)) = _ := h
      rw [h']; exact add_mem (hgen l) (hmem c)
    · obtain ⟨c, h⟩ := hg.2 x hx
      rw [h, add_sub_cancel_left]; exact hmem c
  | inv_mem g hg =>
    have hinv : ∀ v, (mt B g⁻¹).mulVec ((mt B g).mulVec v) = v := fun v => by
      rw [Matrix.mulVec_mulVec, ← mt_mul, inv_mul_cancel, mt_one, Matrix.one_mulVec]
    have h1 : ∀ l, (mt B g⁻¹).mulVec (vecA B (e l)) ∈ spanA B e := by
      intro l
      induction l using WellFoundedLT.induction with
      | ind l ih =>
        obtain ⟨c, hc, h⟩ := hg.1 l
        have h2 := hinv (vecA B (e l))
        have h' : (mt B g).mulVec (vecA B (e l)) = _ := h
        rw [h', Matrix.mulVec_add, ← eq_sub_iff_add_eq] at h2
        rw [h2]
        refine sub_mem (hgen l) ?_
        rw [← Matrix.mulVecLin_apply, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rcases lt_or_ge k l with hk | hk
        · rw [map_smul]; exact Submodule.smul_mem _ _ (ih k hk)
        · simp [hc k hk]
    refine ⟨ext _ h1, fun x hx => ?_⟩
    obtain ⟨c, h⟩ := hg.2 x hx
    have h2 := hinv (vecA B x)
    have h' : (mt B g).mulVec (vecA B x) = _ := h
    rw [h', Matrix.mulVec_add, ← eq_sub_iff_add_eq] at h2
    unfold actV
    rw [h2, sub_sub_cancel_left]
    exact neg_mem (ext _ h1 _ (hmem c))
  | mul g h _ _ ihg ihh =>
    refine ⟨fun s hs => ?_, fun x hx => ?_⟩
    · rw [mt_mul, ← Matrix.mulVec_mulVec]; exact ihg.1 _ (ihh.1 s hs)
    · have := add_mem (ihg.1 _ (ihh.2 x hx)) (ihg.2 x hx)
      have e1 : (mt B g).mulVec (actV B h x - vecA B x) = actV B (g * h) x - actV B g x := by
        rw [Matrix.mulVec_sub]
        unfold actV
        rw [mt_mul, ← Matrix.mulVec_mulVec]
      rwa [e1, sub_add_sub_cancel] at this
end GlobalTheory.BesselCompare
