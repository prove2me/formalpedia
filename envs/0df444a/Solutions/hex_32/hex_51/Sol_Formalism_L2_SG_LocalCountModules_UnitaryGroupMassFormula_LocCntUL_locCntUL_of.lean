-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.locCntUL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:33.961048+00:00
-- url     : https://prove2.me/submissions/ac391ff4-bb73-4962-ae10-8a1303c1ec75

import Definitions.hex_81.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_ThetaMbeU
import Definitions.hex_af.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_LocCntULOf
import Theorems.hex_c4.hex_c7.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_R_eq_O__ee6656ff4171
import Theorems.hex_a5.hex_24.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_dl_full__2b1ccdb21aea
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_64.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_eq_det
import Theorems.hex_7d.hex_6f.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_succ_unit
import Theorems.hex_4d.hex_ce.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_zzplusOf_none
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
theorem _root_.solution
    (h1 : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r n, ThetaMbeU M r n false))
    (h2 : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r, MbeU M r))
    (h3 : Formalism.MainNotions.ThinScalesBound.AllLoc (fun M => ∀ r, CornerU M r)) : Formalism.L2.SG.LocalCountModules.LocCntUL.LocCntUL := by
  intro F _ _ _ E _ _ _ _ M hOK r n hmode V _ _ H hn t₁ f₂ f₂' φ φ' hyp hD Y₁ Y₂ be₁ be₂ al₁ al₂ eY eb
  have hs : M.split = none := by
    cases h : M.split with
    | none => rfl
    | some g => simp [h] at hmode
  have hR : M.R = M.L.O := R_eq_O' hs
  have z₁ : H.ZZplus t₁ = H.Zhat t₁.f t₁.f' := zzplusOf_none hs _ _ _
  have z₂ : HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T' = H.Zhat f₂ f₂' := zzplusOf_none hs _ _ _
  simp only [z₁, z₂] at eY eb
  have hg := hyp.1
  have hrel : H.Dl t₁.f t₁.f' r * H.Dl f₂ f₂' (r + 1) = H.Dl f₂ f₂' r * H.Dl t₁.f t₁.f' (r + 1) :=
    hyp.2.2.2.1.2.2.2.2.2
  have hU1 : IsUnit (H.Dl t₁.f t₁.f' (r + 1)) := dl_succ_unit hyp
  have hY₂ : Y₂.Z.map M.R.subtype = (H.Zhat f₂ f₂').submatrix Fin.castSucc Fin.castSucc := by
    ext a b; exact (eY a b).2
  have hU2r : IsUnit (H.Dl f₂ f₂' r) := by rw [dl_eq_det, ← hY₂]; exact Y₂.unit
  have hU2 : IsUnit (H.Dl f₂ f₂' (r + 1)) := by
    have : IsUnit (H.Dl t₁.f t₁.f' r * H.Dl f₂ f₂' (r + 1)) := by rw [hrel]; exact hU2r.mul hU1
    exact isUnit_of_mul_isUnit_right this
  have hint₁ : ∀ a b, H.Zhat t₁.f t₁.f' a b ∈ M.R := by
    intro a b
    rw [hR]
    exact (hg.1.1.2.2 (t₁.f' b)).1 (hg.1.2.2.1.1.1 b) (t₁.f a) (hg.1.2.1.1.1 a)
  let Z₁ : M.Mat (r + 1) := ⟨Matrix.of fun a b => ⟨H.Zhat t₁.f t₁.f' a b, hint₁ a b⟩, by
    have : (Matrix.of fun a b => (⟨H.Zhat t₁.f t₁.f' a b, hint₁ a b⟩ : M.R)).map M.R.subtype =
      H.Zhat t₁.f t₁.f' := rfl
    rw [this, ← dl_full']; exact hU1⟩
  have hdet : headDet M Z₁.Z * (H.Zhat f₂ f₂').det =
      ((H.Zhat f₂ f₂').submatrix Fin.castSucc Fin.castSucc).det * (Z₁.Z.map M.R.subtype).det := by
    show ((H.Zhat t₁.f t₁.f').submatrix Fin.castSucc Fin.castSucc).det * (H.Zhat f₂ f₂').det =
      ((H.Zhat f₂ f₂').submatrix Fin.castSucc Fin.castSucc).det * (H.Zhat t₁.f t₁.f').det
    rw [← dl_eq_det, ← dl_eq_det, ← dl_full', ← dl_full']
    exact hrel
  by_cases hint : ∀ a b, H.Zhat f₂ f₂' a b ∈ M.R
  · let Z₂ : M.Mat (r + 1) := ⟨Matrix.of fun a b => ⟨H.Zhat f₂ f₂' a b, hint a b⟩, by
      have : (Matrix.of fun a b => (⟨H.Zhat f₂ f₂' a b, hint a b⟩ : M.R)).map M.R.subtype =
        H.Zhat f₂ f₂' := rfl
      rw [this, ← dl_full']; exact hU2⟩
    have e₁ : Z₁.Z.map M.R.subtype = H.ZZplus t₁ := by rw [z₁]; rfl
    have e₂ : Z₂.Z.map M.R.subtype = HermSp.ZZplusOf M (H.Zhat f₂ f₂') t₁.T t₁.T' := by rw [z₂]; rfl
    rw [h1 F E M hOK r n hmode V H hn t₁ f₂ f₂' φ φ' hyp hD Z₁ Z₂ e₁ e₂]
    exact h2 F E M hOK r Z₁ Z₂ Y₁ Y₂ be₁ be₂ al₁ al₂
      (fun a b => ⟨Subtype.ext (eY a b).1, Subtype.ext (eY a b).2⟩)
      (fun a => ⟨Subtype.ext (eb a).1, Subtype.ext (eb a).2.1, Subtype.ext (eb a).2.2.1,
        Subtype.ext (eb a).2.2.2⟩) hdet
  · have hTh : Theta H t₁ ⟨⊥, f₂, f₂', t₁.T, t₁.T'⟩ φ φ' = ∅ := by
      ext θ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hθ
      apply hint
      intro a b
      have hm : MMInt H ⟨⊥, f₂, f₂', t₁.T, t₁.T'⟩ := hθ.2.1
      rw [hR]
      have ha : f₂ a ∈ MMo H ⟨⊥, f₂, f₂', t₁.T, t₁.T'⟩ :=
        Submodule.subset_span ⟨Sum.inl a, by simp only [HermSp.MMfam, hs, Sum.elim_inl]⟩
      have hb : f₂' b ∈ MMo H ⟨⊥, f₂, f₂', t₁.T, t₁.T'⟩ :=
        Submodule.subset_span ⟨Sum.inr b, by simp only [HermSp.MMfam, hs, Sum.elim_inr]⟩
      exact hm _ hb _ ha
    haveI hne : IsEmpty {ψ : M.Cok Y₁ ≃ₗ[M.R] M.Cok Y₂ //
        ψ (Submodule.Quotient.mk be₁) = Submodule.Quotient.mk be₂ ∧
          ∀ v, M.linQ Y₂ al₂ (ψ v) = M.linQ Y₁ al₁ v} := by
      refine ⟨fun ψ => hint ?_⟩
      have hc := h3 F E M hOK r Z₁ (H.Zhat f₂ f₂') Y₁ Y₂ be₁ be₂ al₁ al₂
        (fun a b => ⟨Subtype.ext (eY a b).1, (eY a b).2⟩)
        (fun a => ⟨Subtype.ext (eb a).1, (eb a).2.1, Subtype.ext (eb a).2.2.1, (eb a).2.2.2⟩) hdet ⟨ψ⟩
      intro a b
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · rw [← (eY a' b').2]; exact (Y₂.Z a' b').2
      · rw [← (eb a').2.1]; exact (be₂ a').2
      · rw [← (eb b').2.2.2]; exact (al₂ b').2
      · exact hc
    rw [hTh, Nat.card_of_isEmpty, Model.nIsoBA, Nat.card_of_isEmpty]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
