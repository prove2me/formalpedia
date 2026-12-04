-- Prove2me | Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:08.10786+00:00
-- url     : https://prove2.me/theorems/aa8f4f1a-954f-5ca4-a82f-b010a1066e4a
-- title:
--   Mem Smul Lk
-- statement:
--   Definitions and structural lemmas for Mem Smul Lk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSmulLk.lean

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_ec.hex_17.Thm_Formalism_L2_Herm_hT_crd
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_cf.hex_76.Thm_GlobalTheory_Mem_Col2_Crd_Ortho_gram
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
namespace GlobalTheory.Mem.Col2.HAt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms Matrix
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
abbrev co (S : HSpace E) {n : ℕ} (h : S.rank = n) : S.V ≃ₗ[E] (Fin n → E) :=
  S.frame.equivFun.trans (LinearEquiv.funCongrLeft E E (finCongr h).symm)
abbrev gr (S : HSpace E) {n : ℕ} (h : S.rank = n) : Matrix (Fin n) (Fin n) E :=
  S.gram.reindex (finCongr h) (finCongr h)
theorem hT_co (hc : CMData F E) (S : HSpace E) {n : ℕ} (h : S.rank = n) (x y : S.V) :
    S.hT x y = hform (hc.sig : E →+* E) (gr S h) (co S h x) (co S h y) := by
  subst h
  rw [Formalism.L2.Herm.hT_crd hc]
  rfl
abbrev lc (S : HSpace E) {n : ℕ} (h : S.rank = n) (L : Submodule (𝓞 E) S.V) : Submodule (𝓞 E) (Fin n → E) :=
  L.map (((co S h : S.V ≃ₗ[E] (Fin n → E)) : S.V →ₗ[E] (Fin n → E)).restrictScalars (𝓞 E))
theorem mem_lc (S : HSpace E) {n : ℕ} (h : S.rank = n) (L : Submodule (𝓞 E) S.V) (x : S.V) :
    co S h x ∈ lc S h L ↔ x ∈ L := by
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := (co S h).injective e
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem dual_co (hc : CMData F E) (S : HSpace E) {n : ℕ} (h : S.rank = n) (L : Submodule (𝓞 E) S.V) :
    lc S h (Formalism.HermitianLatticesTheory.dual S.hT L) = dualL (hc.sig : E →+* E) (gr S h) (lc S h L) := by
  subst h
  have key : ((lc S rfl (Formalism.HermitianLatticesTheory.dual S.hT L) : Submodule (𝓞 E) (Fin S.rank → E)) : Set (Fin S.rank → E)) =
      dualSet (hc.sig : E →+* E) (gr S rfl) (lc S rfl L) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩ s ⟨y, hy, rfl⟩
      have := (Formalism.L2.Herm.mem_dual S L x).1 hx y hy
      rw [hT_co hc S rfl] at this
      exact this
    · intro ht
      refine ⟨(co S rfl).symm t, ?_, (co S rfl).apply_symm_apply t⟩
      refine (Formalism.L2.Herm.mem_dual S L _).2 fun y hy => ?_
      rw [hT_co hc S rfl]
      have := ht (co S rfl y) ⟨y, hy, rfl⟩
      rwa [show co S rfl ((co S rfl).symm t) = t from (co S rfl).apply_symm_apply t]
  unfold dualL
  rw [← key, Submodule.span_eq]
theorem lc_sup (S : HSpace E) {n : ℕ} (h : S.rank = n) (L M : Submodule (𝓞 E) S.V) :
    lc S h (L ⊔ M) = lc S h L ⊔ lc S h M := Submodule.map_sup _ _ _
theorem lc_smul (S : HSpace E) {n : ℕ} (h : S.rank = n) (P : Ideal (𝓞 E)) (L : Submodule (𝓞 E) S.V) :
    lc S h (P • L) = P • lc S h L := Submodule.map_smul'' _ _ _
def lin (S : HSpace E) {n : ℕ} (h : S.rank = n) : GL (Fin n) E ≃* (S.V ≃ₗ[E] S.V) :=
  (reGL h.symm E).trans (Formalism.L2.Herm.toGLb S.frame).symm
theorem reGL_lin (S : HSpace E) {n : ℕ} (h : S.rank = n) (γ : GL (Fin n) E) :
    reGL h E (Formalism.L2.Herm.toGLb S.frame (lin S h γ)) = γ := by
  subst h
  ext a b
  simp [lin, reGL]
theorem co_lin (S : HSpace E) {n : ℕ} (h : S.rank = n) (γ : GL (Fin n) E) (x : S.V) :
    co S h (lin S h γ x) = γ.1 *ᵥ co S h x := by
  subst h
  have e : Formalism.L2.Herm.toGLb S.frame (lin S rfl γ) = γ := by
    have := reGL_lin S rfl γ
    have e0 : ∀ g : GL (Fin S.rank) E, reGL rfl E g = g := fun g => by
      ext a b
      simp [reGL]
    rwa [e0] at this
  have e2 : S.frame.equivFun (lin S rfl γ x) = (Formalism.L2.Herm.toGLb S.frame (lin S rfl γ)).1 *ᵥ S.frame.equivFun x :=
    (LinearMap.toMatrix_mulVec_repr S.frame S.frame ((lin S rfl γ : S.V ≃ₗ[E] S.V) : S.V →ₗ[E] S.V) x).symm
  rw [e] at e2
  ext j
  simpa using congrFun e2 j
theorem lin_mem (hc : CMData F E) (S : HSpace E) {n : ℕ} (h : S.rank = n) (γ : GL (Fin n) E)
    (hγ : γ ∈ UJ (hc.sig : E →+* E) (gr S h)) : lin S h γ ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
  intro x y
  rw [hT_co hc S h, hT_co hc S h x y, co_lin, co_lin]
  have e1 : ∀ (s : E →+* E) (J : Matrix (Fin n) (Fin n) E) (a b : Fin n → E), hform s J a b = (s ∘ a) ⬝ᵥ (J *ᵥ b) := fun s J a b => by
    simp only [hform, dotProduct, Matrix.mulVec, Finset.mul_sum, Function.comp, mul_assoc]
  have e2 : ∀ (s : E →+* E) (J g : Matrix (Fin n) (Fin n) E) (a b : Fin n → E),
      hform s J (g *ᵥ a) (g *ᵥ b) = hform s (cT s g * J * g) a b := fun s J g a b => by
    have h : s ∘ (g *ᵥ a) = (g.map s) *ᵥ (s ∘ a) := by
      funext i
      exact RingHom.map_mulVec s g a i
    rw [e1, e1, h, cT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (s ∘ a), Matrix.vecMul_transpose]
  rw [e2]
  exact congrArg (fun J => hform (hc.sig : E →+* E) J (co S h x) (co S h y)) hγ
end Gen
section Dd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}
theorem mem_Ld (i : ℕ) (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (z : (D.sp.X i).V) :
    z ∈ Formalism.L2.Herm.Ld D u i c ↔ crdN D i hi z ∈ Ld D u i hi c := by
  have e : lc (D.sp.X i) (rankN D i hi) (Formalism.L2.Herm.Ld D u i c) = Ld D u i hi c :=
    dual_co D.sp.cm (D.sp.X i) (rankN D i hi) (D.clsLat u i c)
  rw [← e]
  exact (mem_lc (D.sp.X i) (rankN D i hi) _ z).symm
theorem mem_Lk (A : AtTTied u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i)
    (z : (D.sp.X i).V) : z ∈ Formalism.L2.Herm.Lk D u (A.Pv v) i c ↔ crdN D i hi z ∈ Lk A i hi v c := by
  have e : lc (D.sp.X i) (rankN D i hi) (Formalism.L2.Herm.Lk D u (A.Pv v) i c) = Lk A i hi v c := by
    rw [lc_sup, lc_smul]
    exact congrArg₂ (· ⊔ ·) rfl (congrArg (A.Pv v • ·) (dual_co D.sp.cm (D.sp.X i) (rankN D i hi) (D.clsLat u i c)))
  rw [← e]
  exact (mem_lc (D.sp.X i) (rankN D i hi) _ z).symm
theorem mem_smul_Ld (Q : Ideal (𝓞 D.host.E)) (i : ℕ) (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (z : (D.sp.X i).V) :
    z ∈ Q • Formalism.L2.Herm.Ld D u i c ↔ crdN D i hi z ∈ Q • Ld D u i hi c := by
  have e : lc (D.sp.X i) (rankN D i hi) (Q • Formalism.L2.Herm.Ld D u i c) = Q • Ld D u i hi c := by
    rw [lc_smul]
    exact congrArg (Q • ·) (dual_co D.sp.cm (D.sp.X i) (rankN D i hi) (D.clsLat u i c))
  rw [← e]
  exact (mem_lc (D.sp.X i) (rankN D i hi) _ z).symm
theorem mem_smul_Lk (A : AtTTied u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i)
    (z : (D.sp.X i).V) : z ∈ A.Pv v • Formalism.L2.Herm.Lk D u (A.Pv v) i c ↔ crdN D i hi z ∈ A.Pv v • Lk A i hi v c := by
  have e : lc (D.sp.X i) (rankN D i hi) (Formalism.L2.Herm.Lk D u (A.Pv v) i c) = Lk A i hi v c := by
    rw [lc_sup, lc_smul]
    exact congrArg₂ (· ⊔ ·) rfl (congrArg (A.Pv v • ·) (dual_co D.sp.cm (D.sp.X i) (rankN D i hi) (D.clsLat u i c)))
  have e2 : lc (D.sp.X i) (rankN D i hi) (A.Pv v • Formalism.L2.Herm.Lk D u (A.Pv v) i c) = A.Pv v • Lk A i hi v c := by
    rw [lc_smul, e]
  rw [← e2]
  exact (mem_lc (D.sp.X i) (rankN D i hi) _ z).symm
theorem crdN_osmul (i : ℕ) (hi : i ≤ D.R.m) (a : 𝓞 D.host.E) (z : (D.sp.X i).V) :
    crdN D i hi (a • z) = a • crdN D i hi z :=
  LinearMap.map_smul_of_tower (crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)) a z
def toLd (i : ℕ) (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) : Formalism.L2.Herm.Ld D u i c →+ Ld D u i hi c where
  toFun z := ⟨crdN D i hi z.1, (mem_Ld i hi c z.1).1 z.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
def toLk (A : AtTTied u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Formalism.L2.Herm.Lk D u (A.Pv v) i c →+ Lk A i hi v c where
  toFun z := ⟨crdN D i hi z.1, (mem_Lk A i hi v c z.1).1 z.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
variable (A : AtTTied u) (P : ∀ i hi, LvTied u A i hi)
open Classical in

def prH (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) : Formalism.L2.Herm.Ld D u i c →+ (D.fm u).lv i v c :=
  if hi : i ≤ D.R.m then ((P i hi).pr v c).comp (toLd i hi c) else 0
open Classical in

def prkH (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Formalism.L2.Herm.Lk D u (A.Pv v) i c →+ (D.fm u).lk i v c :=
  if hi : i ≤ D.R.m then ((P i hi).prk v c).comp (toLk A i hi v c) else 0
theorem prH_eq {i : ℕ} (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (z : Formalism.L2.Herm.Ld D u i c) :
    prH A P i v c z = (P i hi).pr v c (toLd i hi c z) := by
  simp [prH, hi]
theorem prkH_eq {i : ℕ} (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (z : Formalism.L2.Herm.Lk D u (A.Pv v) i c) :
    prkH A P i v c z = (P i hi).prk v c (toLk A i hi v c z) := by
  simp [prkH, hi]
theorem toLd_smul {i : ℕ} (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (a : 𝓞 D.host.E) (z : Formalism.L2.Herm.Ld D u i c) :
    toLd i hi c (a • z) = a • toLd i hi c z := Subtype.ext (crdN_osmul i hi a z.1)
theorem toLk_smul {i : ℕ} (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (a : 𝓞 D.host.E)
    (z : Formalism.L2.Herm.Lk D u (A.Pv v) i c) : toLk A i hi v c (a • z) = a • toLk A i hi v c z :=
  Subtype.ext (crdN_osmul i hi a z.1)
theorem toLd_surj {i : ℕ} (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) : Function.Surjective (toLd (u := u) i hi c) := fun z =>
  ⟨⟨(crdN D i hi).symm z.1, (mem_Ld i hi c _).2 (by simpa using z.2)⟩, Subtype.ext (by simp [toLd])⟩
theorem toLk_surj {i : ℕ} (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) :
    Function.Surjective (toLk A i hi v c) := fun z =>
  ⟨⟨(crdN D i hi).symm z.1, (mem_Lk A i hi v c _).2 (by simpa using z.2)⟩, Subtype.ext (by simp [toLk])⟩
end Dd
section Mk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (A : AtTTied u) (P : ∀ i hi, LvTied u A i hi)
def UpCl (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i) (y : Formalism.L2.Herm.Ld D u i c) (γ : Formalism.L2.Herm.GX D i) : Prop :=
  Formalism.L2.Herm.SameOff (A.Pv v) (Formalism.HermitianLatticesTheory.gmap γ.1 (D.clsLat u i ((D.fm u).up i v c (prH A P i v c y)))) (D.clsLat u i c) ∧
    Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.HermitianLatticesTheory.gmap γ.1 (D.clsLat u i ((D.fm u).up i v c (prH A P i v c y)))) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.L2.Herm.Ld D u i c) ∧
    Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.HermitianLatticesTheory.gmap γ.1 (Formalism.L2.Herm.Ld D u i ((D.fm u).up i v c (prH A P i v c y)))) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.L2.Herm.Ld D u i c ⊔
        Submodule.span (𝓞 D.host.E) {((D.mem u).A.T : D.host.E)⁻¹ • (y : (D.sp.X i).V)}) ∧
    (∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).up i v c (prH A P i v c y)))
      (hz : ((D.mem u).A.T : D.host.E) • γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Ld D u i c),
      (D.fm u).fv i v _ (prH A P i v _ z) = (D.fm u).fv i v c (prH A P i v c ⟨_, hz⟩)) ∧
    (∀ v', v' ≠ v → ∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).up i v c (prH A P i v c y)))
      (hz : γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Ld D u i c),
      (D.fm u).fv i v' _ (prH A P i v' _ z) = (D.fm u).fv i v' c (prH A P i v' c ⟨_, hz⟩))
def DnCl (i : ℕ) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls i)
    (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (γ : Formalism.L2.Herm.GX D i) : Prop :=
  Formalism.L2.Herm.SameOff (A.Pv v) (Formalism.HermitianLatticesTheory.gmap γ.1 (D.clsLat u i ((D.fm u).dn i v c g))) (D.clsLat u i c) ∧
    Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.HermitianLatticesTheory.gmap γ.1 (Formalism.L2.Herm.Ld D u i ((D.fm u).dn i v c g))) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (D.clsLat u i c) ∧
    (∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).dn i v c g))
      (hz : γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Lk D u (A.Pv v) i c),
      (D.fm u).fv i v _ (prH A P i v _ z) = g (prkH A P i v c ⟨_, hz⟩)) ∧
    (∀ v', v' ≠ v → ∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).dn i v c g))
      (hz : γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Ld D u i c),
      (D.fm u).fv i v' _ (prH A P i v' _ z) = (D.fm u).fv i v' c (prH A P i v' c ⟨_, hz⟩))
def DilCl (i : ℕ) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (c : (D.mem u).C.cls i) (γ : Formalism.L2.Herm.GX D i) : Prop :=
  Formalism.HermitianLatticesTheory.gmap γ.1 (D.clsLat u i ((D.fm u).dil i v a c)) = D.clsLat u i c ∧
    (∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).dil i v a c))
      (hz : γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Ld D u i c),
      (D.fm u).fv i v _ (prH A P i v _ z) = (a : (D.mem u).A.Fv v) * (D.fm u).fv i v c (prH A P i v c ⟨_, hz⟩)) ∧
    (∀ v', v' ≠ v → ∀ (z : Formalism.L2.Herm.Ld D u i ((D.fm u).dil i v a c))
      (hz : γ.1 (z : (D.sp.X i).V) ∈ Formalism.L2.Herm.Ld D u i c),
      (D.fm u).fv i v' _ (prH A P i v' _ z) = (D.fm u).fv i v' c (prH A P i v' c ⟨_, hz⟩))
def SeenCl : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T →
    ∀ (v : (D.mem u).A.vT) (x : 𝓞 D.host.E) (y : D.what₂.LL),
      D.what₂.embLL y = D.host.emb (D.eTau ((D.fm u).tauOf w v)).1 (x : D.host.E) →
      ((0 : WithTop ℤ) < D.what₂.places.val w y ↔
        x ∈ (if (D.fm u).seenP w then A.Pv v else Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) (A.Pv v)))
def DiscCl : Prop :=
  ∀ i, i ≤ D.R.m → ∀ c : (D.mem u).C.cls i,
    Nonempty ((Formalism.L2.Herm.Ld D u i c ⧸ (D.clsLat u i c).comap (Formalism.L2.Herm.Ld D u i c).subtype) ≃ₗ[𝓞 D.host.E]
      (𝓞 D.host.E ⧸ Ideal.span {(((D.mem u).A.T : ℕ) : 𝓞 D.host.E)}))
def gx (i : ℕ) (hi : i ≤ D.R.m) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) : Formalism.L2.Herm.GX D i :=
  ⟨lin (D.sp.X i) (rankN D i hi) γ.1, lin_mem D.sp.cm (D.sp.X i) (rankN D i hi) γ.1 γ.2⟩
theorem crdN_gx (i : ℕ) (hi : i ≤ D.R.m) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (x : (D.sp.X i).V) :
    crdN D i hi ((gx i hi γ).1 x) = γ.1.1 *ᵥ crdN D i hi x :=
  co_lin (D.sp.X i) (rankN D i hi) γ.1 x
theorem hT_crdN (i : ℕ) (hi : i ≤ D.R.m) (x y : (D.sp.X i).V) :
    (D.sp.X i).hT x y = hform (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (crdN D i hi x) (crdN D i hi y) :=
  hT_co D.sp.cm (D.sp.X i) (rankN D i hi) x y
theorem lc_gmap (i : ℕ) (hi : i ≤ D.R.m) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (L : Submodule (𝓞 D.host.E) (D.sp.X i).V) :
    (Formalism.HermitianLatticesTheory.gmap (gx i hi γ).1 L).map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E)) =
      Formalism.L2.Forms.mulLat γ.1.1 (L.map ((crdN D i hi : (D.sp.X i).V →ₗ[D.host.E] (Fin (D.R.N i) → D.host.E)).restrictScalars (𝓞 D.host.E))) := by
  ext x
  simp only [Formalism.HermitianLatticesTheory.gmap, Formalism.L2.Forms.mulLat, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (crdN_gx i hi γ y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, crdN_gx i hi γ y⟩
variable {e : (D.mem u).A.vT ≃ {v : HeightOneSpectrum (𝓞 D.host.F) // (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal}}
  {eF : ∀ v : (D.mem u).A.vT, (D.mem u).A.Fv v ≃+* (𝓞 D.host.F ⧸ (e v).1.asIdeal)}
set_option maxHeartbeats 4000000 in

def mkAtT (he : A.eV = e)
    (hF : ∀ v (a : 𝓞 D.host.F), eF v (A.res v (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a)) = Ideal.Quotient.mk _ a)
    (hseen : SeenCl A) (hdisc : DiscCl (u := u))
    (upG : ∀ i v (c : (D.mem u).C.cls i), Formalism.L2.Herm.Ld D u i c → Formalism.L2.Herm.GX D i)
    (hup : ∀ i, i ≤ D.R.m → ∀ v c (y : Formalism.L2.Herm.Ld D u i c), (D.fm u).fv i v c (prH A P i v c y) = 1 →
      UpCl A P i v c y (upG i v c y))
    (dnG : ∀ i v (c : (D.mem u).C.cls i), Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c) → Formalism.L2.Herm.GX D i)
    (hdn : ∀ i, i ≤ D.R.m → ∀ v c (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)), g ≠ 0 →
      DnCl A P i v c g (dnG i v c g))
    (dilG : ∀ i v, ((D.mem u).A.Fv v)ˣ → (D.mem u).C.cls i → Formalism.L2.Herm.GX D i)
    (hdil : ∀ i, i ≤ D.R.m → ∀ v a c, DilCl A P i v a c (dilG i v a c))
    (lattice₂ : (D.fm u).clsP → Submodule (𝓞 D.host.E) D.sp.X'.V)
    (levP : Formalism.L2.Herm.StepLevel0 D.sp.cm D.sp.X' D.host.g (Formalism.L2.Herm.crdLat D.sp.X' D.sp.X'.L0))
    (clsP : Formalism.L2.Herm.ClassTie D.sp.cm D.sp.X' (Formalism.L2.Herm.crdLat D.sp.X' D.sp.X'.L0) levP.U (D.fm u).stabilizer₂ lattice₂)
    {K : ClsPTied u} (Tl : TilTied u A K (P D.R.m le_rfl))
    (hlat : ∀ c, K.lat c = (lattice₂ c).map ((crdP D : D.sp.X'.V →ₗ[D.host.E] (Fin (D.R.N D.R.m - 1) → D.host.E)).restrictScalars (𝓞 D.host.E))) :
    Formalism.L2.Herm.AtT D u e eF where
  piU := A.piU
  piU_K := A.piU_K
  piU_norm := A.piU_norm
  piU_cong := A.piU_cong
  Pv := A.Pv
  Pv_max v := RingHom.ker_isMaximal_of_surjective (A.res v) (A.res_surj v)
  Pv_pi v := A.res_pi v
  Pv_over v := by
    ext x
    rw [Ideal.mem_comap, ← he]
    exact ((A.res_v v x).symm)
  res := A.res
  res_surj := A.res_surj
  res_ker _ := rfl
  res_F := hF
  seen := hseen
  disc := hdisc
  pr := prH A P
  pr_surj i hi v c x := by
    obtain ⟨z, rfl⟩ := (P i hi).pr_surj v c x
    obtain ⟨y, rfl⟩ := toLd_surj hi c z
    exact ⟨y, prH_eq A P hi v c y⟩
  pr_smul i v c a y := by
    by_cases hi : i ≤ D.R.m
    · rw [prH_eq A P hi, prH_eq A P hi, toLd_smul, (P i hi).pr_smul]
    · simp [prH, hi]
  pr_ker i hi v c y := by
    rw [prH_eq A P hi, (P i hi).pr_ker]
    exact (mem_smul_Ld _ i hi c y.1).symm
  fv_ker i hi v c y := by
    rw [prH_eq A P hi, (P i hi).fv_ker]
    exact (mem_Lk A i hi v c y.1).symm
  prk := prkH A P
  prk_surj i hi v c x := by
    obtain ⟨z, rfl⟩ := (P i hi).prk_surj v c x
    obtain ⟨y, rfl⟩ := toLk_surj A hi v c z
    exact ⟨y, prkH_eq A P hi v c y⟩
  prk_smul i v c a y := by
    by_cases hi : i ≤ D.R.m
    · rw [prkH_eq A P hi, prkH_eq A P hi, toLk_smul, (P i hi).prk_smul]
    · simp [prkH, hi]
  prk_ker i hi v c y := by
    rw [prkH_eq A P hi, (P i hi).prk_ker]
    exact (mem_smul_Lk A i hi v c y.1).symm
  te_tie i hi v c y h1 h := by
    rw [prkH_eq A P hi]
    have hk : crdN D i hi (((D.mem u).A.T : D.host.E) • (y : (D.sp.X i).V)) =
        (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (toLd i hi c y).1 := by
      rw [map_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      rfl
    refine Eq.trans ?_ ((P i hi).te v c (toLd i hi c y) (by rw [prH_eq A P hi] at h1; exact h1)
      (hk ▸ (mem_Lk A i hi v c _).1 h))
    exact congrArg _ (Subtype.ext hk)
  upG := upG
  up_tie i hi v c y h := hup i hi v c y h
  dnG := dnG
  dn_tie i hi v c g h := hdn i hi v c g h
  dilG := dilG
  dil_tie i hi v a c := hdil i hi v a c
  lattice₂ := lattice₂
  levP := levP
  clsP := clsP
  z0 := (crdN D D.R.m le_rfl).symm Tl.z0
  cocycle_zero_mem_invariants := by
    obtain ⟨a, ha⟩ := Tl.lastCoordinateUniformizerVector_spans_orthogonal_line
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    rw [ha, LinearEquiv.eq_symm_apply, map_smul]
    rfl
  hermitianForm_lastCoordinateUniformizerVector_self := by
    rw [hT_crdN D.R.m le_rfl, LinearEquiv.apply_symm_apply]
    exact Tl.hermitianForm_lastCoordinateUniformizerVector_self
  tilG c := gx D.R.m le_rfl (Tl.ga c)
  til_tie c := by
    refine ⟨?_, fun v z a ha => ?_⟩
    · refine Submodule.map_injective_of_injective (f := ((crdN D D.R.m le_rfl : (D.sp.X D.R.m).V →ₗ[D.host.E] (Fin (D.R.N D.R.m) → D.host.E)).restrictScalars (𝓞 D.host.E)))
        (crdN D D.R.m le_rfl).injective ?_
      have h1 := Tl.til_lat c
      rw [hlat c] at h1
      rw [lc_gmap, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      refine h1.trans ?_
      refine congrArg₂ (· ⊔ ·) ?_ ?_
      · rw [← Submodule.map_comp, ← Submodule.map_comp]
        refine congrArg (fun f => Submodule.map f (lattice₂ c)) (LinearMap.ext fun y => ?_)
        show iXc D (crdP D y) = crdN D D.R.m le_rfl (D.sp.iX' y)
        have e3 : (D.sp.X'.frame.equivFun.trans (LinearEquiv.funCongrLeft D.host.E D.host.E (finCongr (rankP D)).symm)).symm (crdP D y) = y :=
          (crdP D).symm_apply_apply y
        simp only [iXc, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [e3]
        rfl
      · simp
    · rw [prH_eq A P le_rfl]
      refine Tl.til_fv v c (toLd _ le_rfl _ z) a ?_
      rw [ha, hT_crdN D.R.m le_rfl, LinearEquiv.apply_symm_apply, crdN_gx]
      rfl
def AdOf {D : D7} (H : Formalism.L2.Herm.HermColsCh D) (u : D.what₂.Word) :
    ∀ i, (D.mem u).C.cls i → (D.mem u).C.cls i → Formalism.L2.Herm.GX D i → (D.mem u).A.vT → Prop
  | 0, c, c', γ, v => Formalism.L2.Herm.Ad0S D H u c c' γ v
  | i + 1, c, c', γ, v => ∀ hm : i + 1 ≤ D.R.m, Formalism.L2.Herm.AdIS D H u (i + 1) (Nat.succ_pos i) hm c c' γ v
def AdC {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (T : FormsTiedSym D u Ch chOf) (i : ℕ) (hi : i ≤ D.R.m)
    (c c' : (D.mem u).C.cls i) (γ : GL (Fin (D.R.N i)) D.host.E) (w : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  (∀ h : i = 0 ∨ i = D.R.m, Formalism.L2.Herm.AdStep (sigD D) (gramN D i hi) (T.cls i hi h).lev.U
    ((T.cls i hi h).y c).1 ((T.cls i hi h).y c').1 γ w) ∧
  ∀ (h1 : 1 ≤ i) (h2 : i + 1 ≤ D.R.m), ∃ hβ : chOf i c' = chOf i c,
    Formalism.L2.Herm.AdStep (sigD D) (gramN D i hi) (T.ch i h1 h2 (chOf i c)).lev.U
      ((T.ch i h1 h2 (chOf i c)).y ⟨c, rfl⟩).1 ((T.ch i h1 h2 (chOf i c)).y ⟨c', hβ⟩).1 γ w
end Mk
end GlobalTheory.Mem.Col2.HAt


