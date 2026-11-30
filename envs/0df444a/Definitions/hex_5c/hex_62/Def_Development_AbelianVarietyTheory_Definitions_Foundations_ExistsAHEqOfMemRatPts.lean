-- Prove2me | Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T03:29:07.209133+00:00
-- url     : https://prove2.me/theorems/5c625038-5c0f-5f21-8e04-f2f626e678a2
-- title:
--   Exists AHEq Of Mem Rat Pts
-- statement:
--   Definitions and structural lemmas for Exists AHEq Of Mem Rat Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAHEqOfMemRatPts.lean

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_ba.hex_bb.Thm_GlobalTheory_AdelicU_matHom_proj
import Theorems.hex_23.hex_28.Thm_GlobalTheory_AdelicU_matHom_projArch
import Theorems.hex_37.hex_d0.Thm_GlobalTheory_AdelicU_projArch_embArch_ne
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_46.hex_af.Thm_GlobalTheory_Doubling_keepsDiag_blkMat
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_1d.hex_6b.Thm_GlobalTheory_Doubling_pairVec_mem_sumLat
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
section Points
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {m n : ℕ}
theorem JR_blkMat (J : Matrix (Fin m) (Fin m) E) (J' : Matrix (Fin n) (Fin n) E) :
    JR (F := F) R (blkMat finSumFinEquiv J J') = blkMat finSumFinEquiv (JR R J) (JR R J') := by
  unfold Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR
  exact blkMat_map _ _ (map_zero _) _ _
theorem JR_dblGram (J : Matrix (Fin n) (Fin n) E) :
    JR (F := F) R (dblGram finSumFinEquiv J) = dblGram finSumFinEquiv (JR R J) := by
  unfold dblGram Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.JR
  rw [blkMat_map _ _ (map_zero _)]
  congr 1
  ext i j
  simp
def sumH {J : Matrix (Fin m) (Fin m) E} {J' : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (m + n)) (Fin (m + n)) E}
    (h : Q = blkMat finSumFinEquiv J J') : HA R σ J × HA R σ J' →* HA R σ Q :=
  sumU (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) finSumFinEquiv (J := JR R J) (J' := JR R J') (Q := JR R Q) (h ▸ JR_blkMat R J J')
variable {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {Q} in

def ioH (h : Q = dblGram finSumFinEquiv J) : HA R σ J × HA R σ J →* HA R σ Q :=
  ioU (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R σ) finSumFinEquiv (J := JR R J) (Q := JR R Q) (h ▸ JR_dblGram R J)
abbrev siegelH : Subgroup (HA R σ Q) := siegelOf finSumFinEquiv (matHom R σ Q)
abbrev aH : siegelH R σ Q →* (R ⊗[F] E)ˣ := aOf finSumFinEquiv (matHom R σ Q)
abbrev unipH : Subgroup (HA R σ Q) := unipOf finSumFinEquiv (matHom R σ Q)
abbrev leviH : Subgroup (HA R σ Q) := leviSubOf finSumFinEquiv (matHom R σ Q)
def detH (J : Matrix (Fin m) (Fin m) E) : HA R σ J →* (R ⊗[F] E)ˣ := Matrix.GeneralLinearGroup.det.comp (matHom R σ J)
variable {R σ Q} (h : Q = dblGram finSumFinEquiv J)
theorem matHom_ioH (g g' : HA R σ J) :
    matHom R σ Q (ioH R σ h (g, g')) = blkGL finSumFinEquiv (matHom R σ J g, matHom R σ J g') := rfl
theorem ioH_mem_siegelH {g g' : HA R σ J} : ioH R σ h (g, g') ∈ siegelH R σ Q ↔ g = g' := by
  rw [mem_siegelOf, matHom_ioH, val_blkGL, keepsDiag_blkMat]
  constructor
  · intro e1
    exact (matHom_injective R σ J (Units.ext e1)).symm
  · rintro rfl
    rfl
def ioDiag : HA R σ J →* siegelH R σ Q :=
  ((ioH R σ h).comp ((MonoidHom.id _).prod (MonoidHom.id _))).codRestrict _ fun _ => (ioH_mem_siegelH h).2 rfl
variable {R' : Type} [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
theorem mapH_mem_siegelH {g : HA R σ Q} (hg : g ∈ siegelH R σ Q) : mapH σ Q φ g ∈ siegelH R' σ Q := by
  rw [mem_siegelOf] at hg ⊢
  exact KeepsDiag.map (e := finSumFinEquiv) hg (Algebra.TensorProduct.map φ (AlgHom.id F E)).toRingHom
variable (σ Q) in

abbrev siegelRat : Subgroup (UJ (σ : E →+* E) Q) := siegelOf finSumFinEquiv (UJ (σ : E →+* E) Q).subtype
end Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
section LocalGlobal
variable (h : Q = dblGram finSumFinEquiv J)
section
omit [NumberField E]
def projP (v : HeightOneSpectrum (𝓞 F)) : siegelH (AF F) σ Q →* siegelH (Fv F v) σ Q :=
  ((proj σ Q v).comp (Subgroup.subtype _)).codRestrict _ fun p => mapH_mem_siegelH _ p.2
def projArchP (w : InfinitePlace F) : siegelH (AF F) σ Q →* siegelH w.Completion σ Q :=
  ((projArch σ Q w).comp (Subgroup.subtype _)).codRestrict _ fun p => mapH_mem_siegelH _ p.2
@[simp] theorem coe_projP (v : HeightOneSpectrum (𝓞 F)) (p : siegelH (AF F) σ Q) :
    (projP v p : GLoc σ Q v) = proj σ Q v p := rfl
@[simp] theorem coe_projArchP (w : InfinitePlace F) (p : siegelH (AF F) σ Q) :
    (projArchP w p : GArch σ Q w) = projArch σ Q w p := rfl
end
theorem mem_siegelH_adelic {g : GAd σ Q} : g ∈ siegelH (AF F) σ Q ↔
    (∀ w, projArch σ Q w g ∈ siegelH _ σ Q) ∧ ∀ v, proj σ Q v g ∈ siegelH _ σ Q := by
  constructor
  · intro hg
    exact ⟨fun w => mapH_mem_siegelH _ hg, fun v => mapH_mem_siegelH _ hg⟩
  · rintro ⟨h1, h2⟩
    rw [mem_siegelOf, keepsDiag_iff]
    intro i j
    apply adele_ext
    · intro w
      have e1 := (keepsDiag_iff _).1 (mem_siegelOf.1 (h1 w)) i j
      rw [matHom_projArch] at e1
      rw [map_add, map_add]
      exact e1
    · intro v
      have e1 := (keepsDiag_iff _).1 (mem_siegelOf.1 (h2 v)) i j
      rw [matHom_proj] at e1
      rw [map_add, map_add]
      exact e1
def embP (v : HeightOneSpectrum (𝓞 F)) : siegelH (Fv F v) σ Q →* siegelH (AF F) σ Q :=
  ((emb σ Q v).comp (Subgroup.subtype _)).codRestrict _ fun p => mem_siegelH_adelic.2
    ⟨fun w => by simp, fun u => by
      by_cases e : u = v
      · subst e; simp
      · simp [proj_emb_ne σ Q e]⟩
def embArchP (w : InfinitePlace F) : siegelH w.Completion σ Q →* siegelH (AF F) σ Q :=
  ((embArch σ Q w).comp (Subgroup.subtype _)).codRestrict _ fun p => mem_siegelH_adelic.2
    ⟨fun u => by
      by_cases e : u = w
      · subst e; simp
      · simp [projArch_embArch_ne σ Q e], fun u => by simp⟩
@[simp] theorem coe_embP (v : HeightOneSpectrum (𝓞 F)) (p : siegelH (Fv F v) σ Q) :
    (embP v p : GAd σ Q) = emb σ Q v p := rfl
@[simp] theorem coe_embArchP (w : InfinitePlace F) (p : siegelH w.Completion σ Q) :
    (embArchP w p : GAd σ Q) = embArch σ Q w p := rfl
end LocalGlobal
section Level
instance isLattice_sumLat (L : Submodule (𝓞 E) (Fin m → E)) (L' : Submodule (𝓞 E) (Fin n → E))
    [h : Submodule.IsLattice E L] [h' : Submodule.IsLattice E L'] :
    Submodule.IsLattice E (sumLat finSumFinEquiv L L') := by
  let φ : ((Fin m → E) × (Fin n → E)) ≃ₗ[E] (Fin (m + n) → E) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ E E).symm.trans (LinearEquiv.funCongrLeft E E finSumFinEquiv.symm)
  have hφ : ∀ x, φ x = pairVec finSumFinEquiv x.1 x.2 := fun x => rfl
  have e : sumLat finSumFinEquiv L L' = (L.prod L').map (φ.toLinearMap.restrictScalars (𝓞 E)) := by
    ext w
    refine ⟨fun hw => ⟨(_, _), hw, pairVec_eta _ w⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact (pairVec_mem_sumLat _).2 hx
  refine ⟨e ▸ (h.fg.prod h'.fg).map _, ?_⟩
  rw [e, Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, Submodule.prod_coe,
    Submodule.span_prod_eq E (zero_mem L) (zero_mem L'), h.span_eq_top, h'.span_eq_top, Submodule.prod_top,
    Submodule.map_top, LinearEquiv.range]
variable (σ Q)
abbrev KFin (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) : Subgroup (GLoc σ Q v) :=
  stabLoc σ Q (sumLat finSumFinEquiv L L) v
abbrev KArch (w : InfinitePlace F) (b : GL (Fin n) (w.Completion ⊗[F] E)) : Subgroup (GArch σ Q w) :=
  stabArch σ Q w (blkGL finSumFinEquiv (b, b))
abbrev KAd (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) : Subgroup (GAd σ Q) :=
  levelAll σ Q (sumLat finSumFinEquiv L L) (blkGL finSumFinEquiv (a, a))
variable {σ Q} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
section
omit [NumberField E]
variable (h : Q = dblGram finSumFinEquiv J)
end
end Level
end GlobalTheory.Doubling
end


