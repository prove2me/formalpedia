-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.starIdentG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:46:31.622992+00:00
-- url     : https://prove2.me/submissions/369fc170-5df9-4f53-8391-3a121586ac62

import Mathlib
import Definitions.hex_03.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarIdentPf
import Definitions.hex_0c.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfE
import Definitions.hex_c0.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohLp
import Theorems.hex_55.hex_16.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_h_smul_right
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bf.hex_7d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_fvec_zero
import Theorems.hex_e0.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_leadMinorE_full
import Theorems.hex_38.hex_52.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_betaP_fix
import Theorems.hex_d6.hex_8b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_gdl_eq
import Theorems.hex_87.hex_88.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_ident_generic
import Theorems.hex_87.hex_94.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_xspan_eq
import Theorems.hex_8f.hex_37.Thm_Formalism_L2_SG_Pf_ScalarFramePf_baseChange_mem_span
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X
import Theorems.hex_d4.hex_aa.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_bc
import Theorems.hex_97.hex_de.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_iso
import Theorems.hex_b0.hex_83.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_mem_X
import Theorems.hex_df.hex_a0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_symm_mem_X
import Theorems.hex_93.hex_29.Thm_Formalism_L2_SG_Pf_ScalarFramePf_dl_loc
import Theorems.hex_db.hex_1b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_bcP
import Theorems.hex_de.hex_6f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_smul_right
import Theorems.hex_fd.hex_46.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_zero_of_smul
import Theorems.hex_21.hex_5f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF
import Theorems.hex_09.hex_a1.Thm_Formalism_L2_SG_Pf_ScalarFramePf_iso_span
import Theorems.hex_95.hex_79.Thm_Formalism_L2_SG_Pf_ScalarFramePf_mem_orthogonal_frame_iff
import Theorems.hex_d5.hex_a4.Thm_Formalism_L2_SG_Pf_ScalarFramePf_mem_perp_span
import Theorems.hex_81.hex_c0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_om_loc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_eb.hex_4f.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_om_combine__ca0f0bb6b391
import Theorems.hex_c8.hex_49.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_omp_combine__0a9c54211f8b
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4
import Theorems.hex_fd.hex_60.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_om__loc_96f541611263
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (γ : TermDef.Term D u u' F0 what₂) (Z : PairVal.MatR D) (hC : Ctx γ Z)
    (hgen : ∀ p, (locH Zd p).IsGeneric (tLoc Zd p γ)) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hZ : ZhatL (lf D F0) F'₂ = Z) (hc : starCompat γ F'₂) (hU : starInU γ F'₂)
    (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (y : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1) → (VS D).V)
    (hiso : ∀ x x', (VS D).hT (g x) (g x') = (VS D).hT x x') (hg1 : ∀ b, g (starFrame γ b) = frame F'₂ b)
    (hform : ∀ v, g v = v + ∑ k, (VS D).hT (Sum.elim (frame (lf D F0)) (starFrame γ) k) v • y k)
    (hom : star (starZh (frame (lf D F0)) (starFrame γ)).det • starOmL (frame (lf D F0)) (frame F'₂) -
        star Z.det • g (starOmL (frame (lf D F0)) (starFrame γ)) ∈ Xsp F'₂) (p : PlF D) :
    LsDatumA.LocalCountHypotheses (locH Zd p) (tLoc Zd p γ) (tLoc Zd p γ).f (locF' Zd p F'₂) (LinearEquiv.refl _ _)
      (FsLoc.starPhi Zd p g hiso (starFrame γ) (frame F'₂) hg1) := by
  set f := frame (lf D F0) with hf
  set f₁ := starFrame γ with hf₁
  set f₂ := frame F'₂ with hf₂
  set H := locH Zd p with hH
  set e := betaP p g with he
  have hisoL : ∀ v w, H.h (e v) (e w) = H.h v w := betaP_iso Zd p g hiso
  have hgs : ∀ b, g.symm (f₂ b) = f₁ b := fun b => by rw [← hg1 b, LinearEquiv.symm_apply_apply]
  have h12 : ∀ x ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)), e x ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) :=
    fun x hx => betaP_mem_X Zd p g f₁ f₂ (sF' Zd p) (isUnit_sF' Zd p)
      (fun a => by rw [hg1]; exact Submodule.subset_span ⟨a, rfl⟩) hx
  have h21 : ∀ x ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)), e.symm x ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) :=
    fun x hx => betaP_symm_mem_X Zd p g f₁ f₂ (sF' Zd p) (isUnit_sF' Zd p)
      (fun a => by rw [hgs]; exact Submodule.subset_span ⟨a, rfl⟩) hx
  have hX0 : ∀ a ∈ H.X (fun a => sF Zd p a • baseChange₂ D p (f a)), ∀ b ∈ H.X (fun a => sF Zd p a • baseChange₂ D p (f a)),
      H.h a b = 0 := by
    apply iso_span
    intro i j
    rw [h_bcP, brS, show (VS D).hT (f j.castSucc) (f i.castSucc) = 0 from
      FsLA.gram_fvec_zero F0 _ _ (Or.inl (Fin.castSucc_lt_last j).ne), map_zero, mul_zero]
  have hX2 : ∀ a ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)), ∀ b ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)),
      H.h a b = 0 := by
    apply iso_span
    intro i j
    rw [h_bcP, brS, show (VS D).hT (f₂ j.castSucc) (f₂ i.castSucc) = 0 from
      FsLA.gram_fvec_zero F'₂.fl _ _ (Or.inl (Fin.castSucc_lt_last j).ne), map_zero, mul_zero]
  have hW0 : ∀ w ∈ H.W0 (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)),
      ∃ w₂ ∈ H.W0 (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)),
        w - w₂ ∈ H.X (fun a => sF Zd p a • baseChange₂ D p (f a)) ∧
        e w - w₂ ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) := by
    intro w hw
    rw [mem_orthogonal_frame_iff] at hw
    have hperp : ∀ k, H.h w (baseChange₂ D p (Sum.elim f f₁ k)) = 0 := by
      rintro (a | b)
      · exact h_zero_of_smul Zd p (isUnit_sF Zd p a) (hw.1 a)
      · exact h_zero_of_smul Zd p (isUnit_sF' Zd p b) (hw.2 b)
    have hew : e w = w := FsLoc.betaP_fix Zd p g _ y hform w hperp
    refine ⟨w, ?_, by rw [sub_self]; exact Submodule.zero_mem _, by rw [hew, sub_self]; exact Submodule.zero_mem _⟩
    rw [mem_orthogonal_frame_iff]
    refine ⟨hw.1, fun b => ?_⟩
    have hb : baseChange₂ D p (f₂ b) ∈ Submodule.span (D.s.atP p).Ep (Set.range fun k => baseChange₂ D p (Sum.elim f f₁ k)) :=
      baseChange_mem_span p _ (hU b)
    have hwp : w ∈ H.perp (Submodule.span (D.s.atP p).Ep (Set.range fun k => baseChange₂ D p (Sum.elim f f₁ k))) := by
      rw [mem_perp_span]; rintro _ ⟨k, rfl⟩; exact hperp k
    show H.h w (sF' Zd p b • baseChange₂ D p (f₂ b)) = 0
    rw [h_smul_right, hwp _ hb, mul_zero]
  have hglob : GDl f f₂ (D.R.rS + 1) • Gom' f f₁ - GDl f f₁ (D.R.rS + 1) • Gom' f f₂ ∈
      Submodule.span D.host.E (Set.range fun a : Fin D.R.rS => f a.castSucc) := by
    rw [FsLoc.gdl_eq, FsLoc.gdl_eq, FsLoc.xspan_eq F0]
    exact hc.2
  have homp : H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) (D.R.rS + 1) •
        H.om' (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) -
      H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) (D.R.rS + 1) •
        H.om' (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) ∈
      H.X (fun a => sF Zd p a • baseChange₂ D p (f a)) := by
    rw [om'_loc, om'_loc, dl_loc Zd p f f₂ (sF Zd p) (sF' Zd p) _ le_rfl,
      dl_loc Zd p f f₁ (sF Zd p) (sF' Zd p) _ le_rfl, FsLoc.omp_combine' p]
    exact Submodule.smul_mem _ _ (bcP_mem_X Zd p f (sF Zd p) (isUnit_sF Zd p) hglob)
  have hglob2 : star (GDl f f₂ (D.R.rS + 1)) • g (Gom f f₁) - star (GDl f f₁ (D.R.rS + 1)) • Gom f f₂ ∈
      Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => f₂ b.castSucc) := by
    rw [FsLoc.gdl_eq, FsLoc.gdl_eq, FsLoc.xspan_eq F'₂.fl, FsLA.leadMinorE_full, FsLA.leadMinorE_full]
    have hn := Submodule.neg_mem _ hom
    rw [neg_sub] at hn
    have hZe : starZh f f₂ = Z := hZ
    rw [hZe]
    exact hn
  have hom' : (Zd.M p).L.cj (H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b))
        (D.R.rS + 1)) • e (H.om (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b))) -
      (Zd.M p).L.cj (H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b))
        (D.R.rS + 1)) • H.om (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) ∈
      H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) := by
    rw [om_loc, om_loc, dl_loc Zd p f f₂ (sF Zd p) (sF' Zd p) _ le_rfl,
      dl_loc Zd p f f₁ (sF Zd p) (sF' Zd p) _ le_rfl, map_smul, betaP_bc, FsLoc.om_combine' Zd p]
    exact Submodule.smul_mem _ _ (bcP_mem_X Zd p f₂ (sF' Zd p) (isUnit_sF' Zd p) hglob2)
  have hrat : H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) D.R.rS *
        H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) (D.R.rS + 1) =
      H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) D.R.rS *
        H.Dl (fun a => sF Zd p a • baseChange₂ D p (f a)) (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) (D.R.rS + 1) := by
    have hr := hc.1
    rw [← FsLoc.gdl_eq, ← FsLoc.gdl_eq, ← FsLoc.gdl_eq, ← FsLoc.gdl_eq] at hr
    rw [dl_loc Zd p f f₁ (sF Zd p) (sF' Zd p) _ (Nat.le_succ _), dl_loc Zd p f f₂ (sF Zd p) (sF' Zd p) _ le_rfl,
      dl_loc Zd p f f₂ (sF Zd p) (sF' Zd p) _ (Nat.le_succ _), dl_loc Zd p f f₁ (sF Zd p) (sF' Zd p) _ le_rfl]
    have h := congrArg (D.s.atP p).ιE hr
    rw [map_mul, map_mul] at h
    linear_combination ((∏ i : Fin D.R.rS, (Zd.M p).L.cj (sF Zd p (Fin.castLE (Nat.le_succ _) i))) *
      (∏ i : Fin D.R.rS, sF' Zd p (Fin.castLE (Nat.le_succ _) i)) *
      ((∏ i : Fin (D.R.rS + 1), (Zd.M p).L.cj (sF Zd p (Fin.castLE le_rfl i))) *
      (∏ i : Fin (D.R.rS + 1), sF' Zd p (Fin.castLE le_rfl i)))) * h
  have hef : ∀ b, e (sF' Zd p b • baseChange₂ D p (f₁ b)) = sF' Zd p b • baseChange₂ D p (f₂ b) := fun b => by
    rw [map_smul, he, betaP_bc, hg1]
  have hz : e (sF' Zd p (Fin.last D.R.rS) • baseChange₂ D p (f₁ (Fin.last D.R.rS))) -
      sF' Zd p (Fin.last D.R.rS) • baseChange₂ D p (f₂ (Fin.last D.R.rS)) ∈ H.X (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) := by
    rw [hef, sub_self]; exact Submodule.zero_mem _
  obtain ⟨hI, hzS⟩ := FsLoc.ident_generic H (tLoc Zd p γ).abelian₂ ⊥ (fun a => sF Zd p a • baseChange₂ D p (f a))
    (fun b => sF' Zd p b • baseChange₂ D p (f₁ b)) (fun b => sF' Zd p b • baseChange₂ D p (f₂ b)) (tLoc Zd p γ).T (tLoc Zd p γ).T'
    e hisoL h12 h21 hX0 hX2 hW0 homp hom' hrat hz
  have hG := hgen p
  have hfr1 := hG.1.2.1
  have hfr2 := hG.1.2.2.1
  refine ⟨hG, ⟨hfr1.2.1, hfr1.2.2.1⟩, ⟨fun a b hab => ?_, ?_⟩, hI, ?_, hzS⟩
  · show H.h (sF' Zd p a • baseChange₂ D p (f₂ a)) (sF' Zd p b • baseChange₂ D p (f₂ b)) = 0
    rw [← hef, ← hef, hisoL]
    exact hfr2.2.1 a b hab
  · show H.h (sF' Zd p (Fin.last _) • baseChange₂ D p (f₂ (Fin.last _))) (sF' Zd p (Fin.last _) • baseChange₂ D p (f₂ (Fin.last _))) = _
    rw [← hef, hisoL]
    exact hfr2.2.2.1
  · intro x x₂ hx hx₂
    have : x = x₂ := Subtype.ext (hx.trans hx₂.symm)
    rw [this]
    rfl
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
