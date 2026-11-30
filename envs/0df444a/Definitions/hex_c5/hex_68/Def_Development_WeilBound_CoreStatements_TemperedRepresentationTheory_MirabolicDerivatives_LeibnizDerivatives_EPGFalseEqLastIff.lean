-- Prove2me | Definitions.hex_c5.hex_68.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_EPGFalseEqLastIff
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_EPGFalseEqLastIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:17:43.800409+00:00
-- url     : https://prove2.me/theorems/c568bd5b-421c-5b83-b7b9-2c0dea3395fa
-- title:
--   EPGFalse Eq Last Iff
-- statement:
--   Definitions and structural lemmas for EPGFalse Eq Last Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/LeibnizDerivatives/EPGFalseEqLastIff.lean

import Mathlib
import Definitions.hex_16.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_ColMatMulGlEmbMat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.BZMir.Leib
@[reducible] def TwoT (V W : Type) : Bool → Type
  | false => V
  | true => W
instance instACGTwoT {V W : Type} [AddCommGroup V] [AddCommGroup W] : ∀ x, AddCommGroup (TwoT V W x)
  | false => inferInstanceAs (AddCommGroup V)
  | true => inferInstanceAs (AddCommGroup W)
instance instModTwoT {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W] :
    ∀ x, Module ℂ (TwoT V W x)
  | false => inferInstanceAs (Module ℂ V)
  | true => inferInstanceAs (Module ℂ W)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def twoRep {r t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W) :
    ∀ x : Bool, Representation ℂ (GL (Two (Fin r) (Fin t) x) k) (TwoT V W x)
  | false => π₁
  | true => π₂
def prod2 {r t N : ℕ} (hN : r + t = N) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W) :=
  multiProd (k := k) (two (stdSum hN)) (twoRep π₁ π₂)
variable (k) in

def eGP (m j : ℕ) : (Σ x, Two (Fin m) (Fin (j + 1)) x) ≃ Fin (m + j + 1) := two (stdSum rfl)
variable (k) in

def MirabolicParabolic (m j : ℕ) : Subgroup (Mir k (m + j)) := (parab k (eGP m j)).comap (Mir k (m + j)).subtype
variable (k) in

def hgpIncl (m j : ℕ) : MirabolicParabolic k m j →* parab k (eGP m j) where
  toFun h := ⟨((h : Mir k (m + j)) : GL (Fin (m + j + 1)) k), h.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem blockIndex_true_last (m j : ℕ) : eGP m j ⟨true, Fin.last j⟩ = Fin.last (m + j) := by
  apply Fin.ext
  first
    | rfl
    | simp [GlobalTheory.BZMir.Leib.eGP, GlobalTheory.SmGL.two, GlobalTheory.SmGL.stdSum]
theorem blockIndex_true_eq_last_iff (m j : ℕ) (b : Fin (j + 1)) : eGP m j ⟨true, b⟩ = Fin.last (m + j) ↔ b = Fin.last j := by
  have hb : ((GlobalTheory.BZMir.Leib.eGP m j ⟨true, b⟩ : Fin (m + j + 1)) : ℕ) = m + (b : ℕ) := by
    first
      | rfl
      | simp [GlobalTheory.BZMir.Leib.eGP, GlobalTheory.SmGL.two, GlobalTheory.SmGL.stdSum]
  rw [Fin.ext_iff, hb, Fin.ext_iff, Fin.val_last, Fin.val_last]
  omega
theorem hgp_block_mem (m j : ℕ) (h : MirabolicParabolic k m j) :
    (leviProj k (eGP m j) (hgpIncl k m j h) true : GL (Fin (j + 1)) k) ∈ Mir k j := by
  refine (GlobalTheory.BZMir.mem_Mir_iff k _).2 ?_
  have hg := (GlobalTheory.BZMir.mem_Mir_iff k _).1 (h : GlobalTheory.BZMir.Mir k (m + j)).2
  funext b
  refine (GlobalTheory.SmGL.leviProj_apply k (GlobalTheory.BZMir.Leib.eGP m j)
    (GlobalTheory.BZMir.Leib.hgpIncl k m j h) true (Fin.last j) b).trans ?_
  change ((((h : GlobalTheory.BZMir.Mir k (m + j)) : GL (Fin (m + j + 1)) k) : Matrix (Fin (m + j + 1)) (Fin (m + j + 1)) k)
    (GlobalTheory.BZMir.Leib.eGP m j ⟨true, Fin.last j⟩) (GlobalTheory.BZMir.Leib.eGP m j ⟨true, b⟩)) = _
  rw [GlobalTheory.BZMir.Leib.blockIndex_true_last, hg]
  by_cases hb : b = Fin.last j
  · subst hb
    simp [GlobalTheory.BZMir.eLast, GlobalTheory.BZMir.Leib.blockIndex_true_last]
  · have hne : GlobalTheory.BZMir.Leib.eGP m j ⟨true, b⟩ ≠ Fin.last (m + j) :=
      fun h' => hb ((GlobalTheory.BZMir.Leib.blockIndex_true_eq_last_iff m j b).1 h')
    simp [GlobalTheory.BZMir.eLast, Pi.single_apply, hne, hb]
variable (k) in

def gpProj (m j : ℕ) : MirabolicParabolic k m j →* GL (Fin m) k × Mir k j :=
  MonoidHom.prod ((Pi.evalMonoidHom (fun x => GL (Two (Fin m) (Fin (j + 1)) x) k) false).comp
      ((leviProj k (eGP m j)).comp (hgpIncl k m j)))
    (((Pi.evalMonoidHom (fun x => GL (Two (Fin m) (Fin (j + 1)) x) k) true).comp
      ((leviProj k (eGP m j)).comp (hgpIncl k m j))).codRestrict (Mir k j) (hgp_block_mem m j))
def prodGP {m j : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin m) k) V) (τ : Representation ℂ (Mir k j) W) :
    Representation ℂ (Mir k (m + j)) (cIndSpace (MirabolicParabolic k m j) ((extTensor ρ τ).comp (gpProj k m j))) :=
  cInd (MirabolicParabolic k m j) ((extTensor ρ τ).comp (gpProj k m j))
variable (k) in

def ePG (i t : ℕ) : (Σ x, Two (Fin (i + 1)) (Fin t) x) ≃ Fin (i + t + 1) :=
  two ((Equiv.sumCongr (finSumFinEquiv.symm : Fin (i + 1) ≃ Fin i ⊕ Fin 1) (Equiv.refl (Fin t))).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl (Fin i)) (Equiv.sumComm (Fin 1) (Fin t))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv)))))
variable (k) in

def HPG (i t : ℕ) : Subgroup (Mir k (i + t)) := (parab k (ePG i t)).comap (Mir k (i + t)).subtype
variable (k) in

def hpgIncl (i t : ℕ) : HPG k i t →* parab k (ePG i t) where
  toFun h := ⟨((h : Mir k (i + t)) : GL (Fin (i + t + 1)) k), h.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem ePG_false_last (i t : ℕ) : ePG i t ⟨false, Fin.last i⟩ = Fin.last (i + t) := by
  apply Fin.ext
  simp [GlobalTheory.BZMir.Leib.ePG, GlobalTheory.SmGL.two, finSumFinEquiv_symm_last]
theorem ePG_false_eq_last_iff (i t : ℕ) (b : Fin (i + 1)) : ePG i t ⟨false, b⟩ = Fin.last (i + t) ↔ b = Fin.last i := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hb
    have h2 := congrArg Fin.val h
    have ha := a.isLt
    simp [GlobalTheory.BZMir.Leib.ePG, GlobalTheory.SmGL.two,
      finSumFinEquiv_symm_apply_castSucc] at h2 <;> omega
  · rintro rfl
    exact GlobalTheory.BZMir.Leib.ePG_false_last i t
theorem hpg_block_mem (i t : ℕ) (h : HPG k i t) :
    (leviProj k (ePG i t) (hpgIncl k i t h) false : GL (Fin (i + 1)) k) ∈ Mir k i := by
  refine (GlobalTheory.BZMir.mem_Mir_iff k _).2 ?_
  have hg := (GlobalTheory.BZMir.mem_Mir_iff k _).1 (h : GlobalTheory.BZMir.Mir k (i + t)).2
  funext b
  refine (GlobalTheory.SmGL.leviProj_apply k (GlobalTheory.BZMir.Leib.ePG i t)
    (GlobalTheory.BZMir.Leib.hpgIncl k i t h) false (Fin.last i) b).trans ?_
  change ((((h : GlobalTheory.BZMir.Mir k (i + t)) : GL (Fin (i + t + 1)) k) : Matrix (Fin (i + t + 1)) (Fin (i + t + 1)) k)
    (GlobalTheory.BZMir.Leib.ePG i t ⟨false, Fin.last i⟩) (GlobalTheory.BZMir.Leib.ePG i t ⟨false, b⟩)) = _
  rw [GlobalTheory.BZMir.Leib.ePG_false_last, hg]
  by_cases hb : b = Fin.last i
  · subst hb
    simp [GlobalTheory.BZMir.eLast, GlobalTheory.BZMir.Leib.ePG_false_last]
  · have hne : GlobalTheory.BZMir.Leib.ePG i t ⟨false, b⟩ ≠ Fin.last (i + t) :=
      fun h' => hb ((GlobalTheory.BZMir.Leib.ePG_false_eq_last_iff i t b).1 h')
    simp [GlobalTheory.BZMir.eLast, Pi.single_apply, hne, hb]
variable (k) in

def pgProj (i t : ℕ) : HPG k i t →* Mir k i × GL (Fin t) k :=
  MonoidHom.prod
    (((Pi.evalMonoidHom (fun x => GL (Two (Fin (i + 1)) (Fin t) x) k) false).comp
      ((leviProj k (ePG i t)).comp (hpgIncl k i t))).codRestrict (Mir k i) (hpg_block_mem i t))
    ((Pi.evalMonoidHom (fun x => GL (Two (Fin (i + 1)) (Fin t) x) k) true).comp
      ((leviProj k (ePG i t)).comp (hpgIncl k i t)))
def prodPG {i t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W) :
    Representation ℂ (Mir k (i + t)) (cIndSpace (HPG k i t) ((extTensor τ σ).comp (pgProj k i t))) :=
  cInd (HPG k i t) ((extTensor τ σ).comp (pgProj k i t))
end GlobalTheory.BZMir.Leib
end


