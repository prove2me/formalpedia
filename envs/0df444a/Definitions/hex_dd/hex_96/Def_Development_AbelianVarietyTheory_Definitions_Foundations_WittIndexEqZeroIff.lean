-- Prove2me | Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T02:05:46.174722+00:00
-- url     : https://prove2.me/theorems/dd9627bd-4d2a-59bb-a88d-4d75d99a3dc6
-- title:
--   Witt Index Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Witt Index Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_f9.hex_18.Thm_GlobalTheory_AutFunCompare_exists_colSpan
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_AutFunCompare_mem_extSub_colSpan
import Theorems.hex_35.hex_e6.Thm_GlobalTheory_AutFunCompare_mem_perp_colSpan
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_AutFunCompare_repr_vecOf
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
namespace GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
section Perp
variable {V : HSpace E}
theorem mem_perp {W : Submodule E V.V} {y : V.V} : y ∈ perp V W ↔ ∀ x ∈ W, V.hD y x = 0 := by
  simp [perp, Submodule.mem_iInf, HSpace.hD]
theorem perp_anti {A B : Submodule E V.V} (h : A ≤ B) : perp V B ≤ perp V A :=
  fun _ hy => mem_perp.2 fun x hx => mem_perp.1 hy x (h hx)
@[simp] theorem perp_bot : perp V ⊥ = ⊤ :=
  eq_top_iff.2 fun y _ => mem_perp.2 fun x hx => by simp [(Submodule.mem_bot E).1 hx, HSpace.hD]
@[simp] theorem perp_top : perp V ⊤ = ⊥ :=
  eq_bot_iff.2 fun y hy => V.nondeg.2 y fun x => mem_perp.1 hy x trivial
end Perp
section Ext
variable (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
omit [NumberField F]
theorem coordR_mem {W : Submodule E V.V} {x : V.V} (hx : x ∈ W) : coordR (F := F) V R x ∈ extSub (F := F) V R W :=
  Submodule.subset_span ⟨x, hx, rfl⟩
theorem extSub_mono {A B : Submodule E V.V} (h : A ≤ B) : extSub (F := F) V R A ≤ extSub (F := F) V R B :=
  Submodule.span_mono (Set.image_mono h)
theorem mulVec_mem_extSub {W : Submodule E V.V} {r : ℕ} (M : Matrix (Fin V.rank) (Fin r) E)
    (h : ∀ k, vecOf V (Mᵀ k) ∈ W) (a : Fin r → R ⊗[F] E) :
    M.map (inclR (F := F) R) *ᵥ a ∈ extSub (F := F) V R W :=
  extSub_mono V R (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact h k) : colSpan V M ≤ W)
    ((mem_extSub_colSpan V R M _).2 ⟨a, rfl⟩)
theorem map_mulVec_coordR {r : ℕ} (M : Matrix (Fin r) (Fin V.rank) E) (x : V.V) :
    M.map (inclR (F := F) R) *ᵥ coordR (F := F) V R x = fun i => inclR R ((M *ᵥ fun j => V.frame.repr x j) i) :=
  funext fun i => (RingHom.map_mulVec (inclR (F := F) R) M (fun j => V.frame.repr x j) i).symm
theorem mem_extSub_iff_of_ker {W : Submodule E V.V} {r : ℕ} (T : Matrix (Fin r) (Fin V.rank) E)
    (P : Matrix (Fin V.rank) (Fin r) E) (hP : T * P * T = T)
    (hW : ∀ x, x ∈ W ↔ (T *ᵥ fun j => V.frame.repr x j) = 0) (y : Fin V.rank → R ⊗[F] E) :
    y ∈ extSub (F := F) V R W ↔ T.map (inclR (F := F) R) *ᵥ y = 0 := by
  constructor
  · intro hy
    refine (Submodule.span_le (p := LinearMap.ker (T.map (inclR (F := F) R)).mulVecLin)).2 ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    change T.map (inclR (F := F) R) *ᵥ coordR V R x = 0
    rw [map_mulVec_coordR, (hW x).1 hx]
    funext i; simp
  · intro hy
    have h := mulVec_mem_extSub (F := F) V R (W := W) (1 - P * T) (fun k => (hW _).2 (by
      have : T * (1 - P * T) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hP, Matrix.mul_one, sub_self]
      funext i
      simp only [repr_vecOf]
      exact congrFun (congrFun this i) k)) y
    rwa [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, sub_zero] at h
theorem exists_cut (W : Submodule E V.V) : ∃ T : Matrix (Fin V.rank) (Fin V.rank) E, T * 1 * T = T ∧
    ∀ x, x ∈ W ↔ (T *ᵥ fun j => V.frame.repr x j) = 0 := by
  obtain ⟨U, hU⟩ := W.exists_isCompl
  let π : V.V →ₗ[E] V.V := U.projection W hU.symm
  refine ⟨LinearMap.toMatrix V.frame V.frame π, ?_, fun x => ?_⟩
  · rw [Matrix.mul_one, ← LinearMap.toMatrix_mul, (Submodule.isIdempotentElem_projection hU.symm).eq]
  · have := LinearMap.toMatrix_mulVec_repr V.frame V.frame π x
    rw [show (fun j => V.frame.repr x j) = ⇑(V.frame.repr x) from rfl, this, Finsupp.coe_eq_zero,
      LinearEquiv.map_eq_zero_iff, Submodule.projection_apply_eq_zero_iff]
@[simp] theorem extSub_bot : extSub (F := F) V R ⊥ = ⊥ :=
  Submodule.span_eq_bot.2 (by rintro _ ⟨x, hx, rfl⟩; funext i; simp [coordR, (Submodule.mem_bot E).1 hx])
@[simp] theorem extSub_top : extSub (F := F) V R ⊤ = ⊤ :=
  eq_top_iff.2 fun y _ => (mem_extSub_iff_of_ker V R (r := 0) 0 0 (by simp) (fun _ => by simp [eq_iff_true_of_subsingleton]) y).2
    (Subsingleton.elim _ _)
variable {R} {R' : Type} [CommRing R'] [Algebra F R']
def mapVec (φ : R →ₐ[F] R') (y : Fin V.rank → R ⊗[F] E) : Fin V.rank → R' ⊗[F] E :=
  fun i => Algebra.TensorProduct.map φ (AlgHom.id F E) (y i)
@[simp] theorem mapVec_coordR (φ : R →ₐ[F] R') (x : V.V) : mapVec V φ (coordR V R x) = coordR V R' x := by
  funext i; simp [mapVec, coordR, inclR]
end Ext
section Form
variable (hc : CMData F E) (V : HSpace E) {R : Type} [CommRing R] [Algebra F R]
theorem hR_eq (x y : Fin V.rank → R ⊗[F] E) : hR R hc.sig V.gram x y =
    (fun i => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig (x i)) ⬝ᵥ (V.gram.map (inclR (F := F) R) *ᵥ y) := by
  simp only [hR, hform, JR, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
theorem hR_mulVec {r : ℕ} (M : Matrix (Fin V.rank) (Fin r) (R ⊗[F] E)) (a : Fin r → R ⊗[F] E)
    (y : Fin V.rank → R ⊗[F] E) : hR R hc.sig V.gram (M *ᵥ a) y = (fun i => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig (a i)) ⬝ᵥ
      ((cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig) M * V.gram.map (inclR (F := F) R)) *ᵥ y) := by
  rw [hR_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (cT _ M)]
  congr 1
  funext i
  exact (RingHom.map_mulVec _ M a i).trans (congrFun (Matrix.vecMul_transpose _ _).symm i)
theorem hR_act (g : HA R hc.sig V.gram) (x y : Fin V.rank → R ⊗[F] E) :
    hR R hc.sig V.gram (act hc V g x) (act hc V g y) = hR R hc.sig V.gram x y := by
  have hg : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR R hc.sig) (HA.mat R hc.sig V.gram g).1 * V.gram.map (inclR (F := F) R) *
    (HA.mat R hc.sig V.gram g).1 = V.gram.map (inclR (F := F) R) := g.2
  rw [act, hR_mulVec, act, Matrix.mulVec_mulVec, hg, hR_eq]
theorem hR_act_sub (g : HA R hc.sig V.gram) (x y : Fin V.rank → R ⊗[F] E) :
    hR R hc.sig V.gram x (act hc V g y - y) = hR R hc.sig V.gram (act hc V g⁻¹ x - x) y := by
  have h := hR_act hc V g (act hc V g⁻¹ x) y
  rw [← act_mul, mul_inv_cancel, act_one] at h
  simp only [hR_eq, Matrix.mulVec_sub, dotProduct_sub, Pi.sub_apply, map_sub] at h ⊢
  rw [h, ← sub_dotProduct]
  rfl
theorem mem_extSub_perp {W : Submodule E V.V} {y : Fin V.rank → R ⊗[F] E} :
    y ∈ extSub (F := F) V R (perp V W) ↔ ∀ x ∈ extSub (F := F) V R W, hR R hc.sig V.gram x y = 0 := by
  obtain ⟨r, C, hC, rfl⟩ := exists_colSpan V W
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective C.mulVecLin
    (LinearMap.ker_eq_bot.2 (Matrix.mulVec_injective_iff.2 hC))
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin r) (Fin V.rank) E, L * C = 1 :=
    ⟨LinearMap.toMatrix' l, by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hl⟩
  have hT : cT (hc.sig : E →+* E) C * V.gram * (V.gram⁻¹ * cT (hc.sig : E →+* E) L) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ (gram_det_isUnit V), ← _root_.Formalism.UG.cT_mul, hL, _root_.Formalism.UG.cT_one]
  rw [mem_extSub_iff_of_ker V R _ _ (by rw [hT, Matrix.one_mul]) (mem_perp_colSpan hc V C), Matrix.map_mul,
    ← GlobalTheory.AutFunCounterexample.cT_map_gen]
  simp only [mem_extSub_colSpan]
  constructor
  · rintro h _ ⟨a, rfl⟩
    rw [hR_mulVec, h, dotProduct_zero]
  · intro h
    funext k
    have := h _ ⟨Pi.single k 1, rfl⟩
    rw [hR_mulVec] at this
    simpa [dotProduct, Pi.single_apply, apply_ite] using this
end Form
section Step
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
def trivOn (A B : Submodule E V.V) : Subgroup (HA R hc.sig V.gram) where
  carrier := {g | g ∈ parab hc V R A ∧ ∀ y ∈ extSub (F := F) V R B, act hc V g y - y ∈ extSub (F := F) V R A}
  one_mem' := ⟨one_mem _, fun y _ => by rw [act_one, sub_self]; exact zero_mem _⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun y hy => by
    have e : act hc V (a * b) y - y = act hc V a (act hc V b y - y) + (act hc V a y - y) := by
      rw [act_sub, act_mul]; abel
    rw [e]; exact add_mem ((ha.1 _).1 (hb.2 y hy)) (ha.2 y hy)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun y hy => by
    have e : act hc V a⁻¹ y - y = -act hc V a⁻¹ (act hc V a y - y) := by rw [act_sub, act_inv]; abel
    rw [e]; exact neg_mem ((inv_mem ha.1 _).1 (ha.2 y hy))⟩
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
theorem mem_parab_iff_maps : g ∈ parab hc V R W ↔ ∀ y ∈ extSub (F := F) V R W, act hc V g y ∈ extSub (F := F) V R W := by
  refine ⟨fun h y => (h y).1, fun h y => ⟨h y, fun hy => ?_⟩⟩
  let f := (HA.mat R hc.sig V.gram g).1.mulVecLin
  have hs : Function.Surjective ((extSub (F := F) V R W).mapQ (extSub (F := F) V R W) f h) := fun q => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Submodule.Quotient.mk (act hc V g⁻¹ z), congrArg Submodule.Quotient.mk ?_⟩
    change act hc V g _ = z
    rw [← act_mul, mul_inv_cancel, act_one]
  refine (Submodule.Quotient.mk_eq_zero _).1 (OrzechProperty.injective_of_surjective_endomorphism _ hs ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 hy
theorem mem_parab : g ∈ parab hc V R W ↔ ∀ x ∈ W, act hc V g (coordR V R x) ∈ extSub (F := F) V R W :=
  mem_parab_iff_maps.trans ⟨fun h _ hx => h _ (coordR_mem V R hx), fun h _ hy =>
    (Submodule.span_le (p := (extSub (F := F) V R W).comap (HA.mat R hc.sig V.gram g).1.mulVecLin)).2
      (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy⟩
@[simp] theorem parab_bot : parab hc V R ⊥ = ⊤ :=
  eq_top_iff.2 fun g _ => mem_parab_iff_maps.2 fun y hy => by
    rw [extSub_bot, Submodule.mem_bot] at hy ⊢
    rw [hy, act, Matrix.mulVec_zero]
theorem parab_le_perp : parab hc V R W ≤ parab hc V R (perp V W) := fun g hg =>
  mem_parab_iff_maps.2 fun y hy => (mem_extSub_perp hc V).2 fun x hx => by
    rw [← hR_act hc V g⁻¹, act_inv]
    exact (mem_extSub_perp hc V).1 hy _ ((inv_mem hg x).1 hx)
theorem mem_trivOn_iff_maps (h : A ≤ B) :
    g ∈ trivOn hc V R A B ↔ ∀ y ∈ extSub (F := F) V R B, act hc V g y - y ∈ extSub (F := F) V R A :=
  ⟨fun h => h.2, fun h' => ⟨mem_parab_iff_maps.2 fun y hy => by
    simpa using add_mem (h' y (extSub_mono V R h hy)) hy, h'⟩⟩
theorem mem_trivOn (h : A ≤ B) : g ∈ trivOn hc V R A B ↔
    ∀ x ∈ B, act hc V g (coordR V R x) - coordR V R x ∈ extSub (F := F) V R A :=
  (mem_trivOn_iff_maps h).trans ⟨fun h _ hx => h _ (coordR_mem V R hx), fun h _ hy =>
    ((Submodule.span_le (p := (extSub (F := F) V R A).comap
      ((HA.mat R hc.sig V.gram g).1.mulVecLin - LinearMap.id))).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy :)⟩
theorem trivOn_le_trivOn_perp (h : A ≤ B) : trivOn hc V R A B ≤ trivOn hc V R (perp V B) (perp V A) := fun g hg =>
  (mem_trivOn_iff_maps (perp_anti h)).2 fun y hy => (mem_extSub_perp hc V).2 fun x hx => by
    rw [hR_act_sub]
    exact (mem_extSub_perp hc V).1 hy _ ((inv_mem hg).2 x hx)
theorem conj_mem_trivOn {p : HA R hc.sig V.gram} (hA : p ∈ parab hc V R A) (hB : p ∈ parab hc V R B)
    (hg : g ∈ trivOn hc V R A B) : p * g * p⁻¹ ∈ trivOn hc V R A B :=
  ⟨mul_mem (mul_mem hA hg.1) (inv_mem hA), fun y hy => by
    have := (hA _).1 (hg.2 _ ((inv_mem hB y).1 hy))
    rwa [act_sub, ← act_mul, ← act_mul, ← act_mul, mul_inv_cancel, act_one] at this⟩
@[simp] theorem trivOn_bot_top : trivOn hc V R ⊥ ⊤ = ⊥ :=
  eq_bot_iff.2 fun g hg => HA_ext _ _ fun r s => by
    have := hg.2 (Pi.single s 1) (by simp)
    rw [extSub_bot, Submodule.mem_bot, sub_eq_zero] at this
    have e := congrFun (this.trans (act_one hc V _).symm) r
    simpa only [act, Matrix.mulVec_single_one, Matrix.col_apply] using e
variable {R' : Type} [CommRing R'] [Algebra F R']
end Step
section Closed
variable {hc : CMData F E} {V : HSpace E} {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
  [IsTopologicalRing R] [T2Space R]
theorem isClosed_act_sub_mem (W : Submodule E V.V) (y z : Fin V.rank → R ⊗[F] E) :
    IsClosed {g : HA R hc.sig V.gram | act hc V g y - z ∈ extSub (F := F) V R W} := by
  obtain ⟨T, h1, h2⟩ := exists_cut V W
  have : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (R ⊗[F] E) := IsModuleTopology.isTopologicalRing R _
  have : T2Space (R ⊗[F] E) :=
    .of_injective_continuous (f := (Algebra.TensorProduct.basis R (Module.finBasis F E)).equivFun)
      (LinearEquiv.injective _) (IsModuleTopology.continuous_of_linearMap
        (Algebra.TensorProduct.basis R (Module.finBasis F E)).equivFun.toLinearMap)
  have hm : Continuous fun g : HA R hc.sig V.gram => (HA.mat _ hc.sig V.gram g).1 :=
    Units.continuous_val.comp continuous_subtype_val
  simp only [mem_extSub_iff_of_ker V _ T 1 h1 h2]
  exact isClosed_eq (continuous_const.matrix_mulVec ((hm.matrix_mulVec continuous_const).sub continuous_const))
    continuous_const
theorem isClosed_parab (W : Submodule E V.V) : IsClosed (parab hc V R W : Set (HA R hc.sig V.gram)) := by
  convert isClosed_biInter fun x (_ : x ∈ W) => isClosed_act_sub_mem (hc := hc) W (coordR V R x) 0 using 1
  ext g
  simpa using mem_parab
theorem isClosed_trivOn {A B : Submodule E V.V} (h : A ≤ B) :
    IsClosed (trivOn hc V R A B : Set (HA R hc.sig V.gram)) := by
  convert isClosed_biInter fun x (_ : x ∈ B) => isClosed_act_sub_mem (hc := hc) A (coordR V R x) (coordR V R x) using 1
  ext g
  simpa using mem_trivOn h
end Closed
section Adelic
open GlobalTheory.AdelicU
variable {hc : CMData F E} {V : HSpace E} {A B W : Submodule E V.V} {g : GAd hc.sig V.gram}
end Adelic
section Rat
variable (hc : CMData F E) (V : HSpace E)
def ratAct (γ : GRat hc V) : V.V →ₗ[E] V.V := Matrix.toLin V.frame V.frame γ.1.1
variable {hc V} (R : Type) [CommRing R] [Algebra F R] {A B W : Submodule E V.V} {γ : GRat hc V}
variable [Nontrivial R]
end Rat
structure IsoFlag (V : HSpace E) where

  k : ℕ

  X : Fin (k + 1) → Submodule E V.V
  zero : X 0 = ⊥
  strictMono : StrictMono X
  iso : X (Fin.last k) ≤ perp V (X (Fin.last k))
namespace IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
def Proper : Prop := 0 < 𝔉.k
abbrev top : Submodule E V.V := 𝔉.X (Fin.last 𝔉.k)
theorem le_top (i : Fin (𝔉.k + 1)) : 𝔉.X i ≤ 𝔉.top := 𝔉.strictMono.monotone (Fin.le_last i)
theorem le_succ (i : Fin 𝔉.k) : 𝔉.X i.castSucc ≤ 𝔉.X i.succ := 𝔉.strictMono.monotone i.castSucc_le_succ
theorem le_perp (i j : Fin (𝔉.k + 1)) : 𝔉.X i ≤ perp V (𝔉.X j) :=
  (𝔉.le_top i).trans (𝔉.iso.trans (perp_anti (𝔉.le_top j)))
theorem isIsotropic {i : Fin (𝔉.k + 1)} (hi : i ≠ 0) : IsIsotropic V (𝔉.X i) :=
  ⟨𝔉.zero ▸ (𝔉.strictMono (Fin.pos_iff_ne_zero.2 hi)).ne', 𝔉.le_perp i i⟩
variable (V) in

def nil : IsoFlag V := ⟨0, fun _ => ⊥, rfl, Fin.strictMono_iff_lt_succ.2 fun i => i.elim0, bot_le⟩
def single {W : Submodule E V.V} (hW : IsIsotropic V W) : IsoFlag V :=
  ⟨1, ![⊥, W], rfl, Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact bot_lt_iff_ne_bot.2 hW.1, hW.2⟩
def ofVectors {r : ℕ} (e : Fin r → V.V) (he : LinearIndependent E e) (h0 : ∀ a b, V.hD (e a) (e b) = 0) : IsoFlag V where
  k := r
  X i := Submodule.span E (e '' {j | j.val < i.val})
  zero := by simp
  strictMono := fun i j hij => by
    refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono fun a (h : a.val < i.val) => h.trans hij)) fun h => ?_
    have hi : i.val < r := lt_of_lt_of_le hij (Nat.lt_succ_iff.1 j.2)
    refine he.notMem_span_image (s := {j | j.val < i.val}) (x := ⟨i, hi⟩) (lt_irrefl i.val) ?_
    exact h.ge (Submodule.subset_span ⟨_, hij, rfl⟩)
  iso := Submodule.span_le.2 (by
    rintro _ ⟨a, -, rfl⟩
    refine mem_perp.2 fun x hx => ?_
    refine (Submodule.span_le (p := LinearMap.ker (V.hT.flip (e a)))).2 ?_ hx
    rintro _ ⟨b, -, rfl⟩
    exact h0 a b)
section Points
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
def par : Subgroup (HA R hc.sig V.gram) := ⨅ i, parab hc V R (𝔉.X i)
def unip : Subgroup (HA R hc.sig V.gram) :=
  (⨅ i : Fin 𝔉.k, trivOn hc V R (𝔉.X i.castSucc) (𝔉.X i.succ)) ⊓ trivOn hc V R 𝔉.top (perp V 𝔉.top) ⊓
    ⨅ i : Fin 𝔉.k, trivOn hc V R (perp V (𝔉.X i.succ)) (perp V (𝔉.X i.castSucc))
def parRat : Subgroup (GRat hc V) := (𝔉.par hc F).comap (diagH hc.sig V.gram F)
def unipRat : Subgroup (GRat hc V) := (𝔉.unip hc F).comap (diagH hc.sig V.gram F)
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
theorem mem_par : g ∈ 𝔉.par hc R ↔ ∀ i, g ∈ parab hc V R (𝔉.X i) := Subgroup.mem_iInf
theorem mem_unip : g ∈ 𝔉.unip hc R ↔ (∀ i : Fin 𝔉.k, g ∈ trivOn hc V R (𝔉.X i.castSucc) (𝔉.X i.succ)) ∧
    g ∈ trivOn hc V R 𝔉.top (perp V 𝔉.top) := by
  simp only [unip, Subgroup.mem_inf, Subgroup.mem_iInf]
  exact and_iff_left_of_imp fun h i => trivOn_le_trivOn_perp (𝔉.le_succ i) (h.1 i)
variable (𝔉 hc R)
variable {𝔉 hc R} in

theorem conj_mem_unip {p : HA R hc.sig V.gram} (hp : p ∈ 𝔉.par hc R) (hg : g ∈ 𝔉.unip hc R) :
    p * g * p⁻¹ ∈ 𝔉.unip hc R :=
  mem_unip.2 ⟨fun i => conj_mem_trivOn (mem_par.1 hp _) (mem_par.1 hp _) ((mem_unip.1 hg).1 i),
    conj_mem_trivOn (mem_par.1 hp _) (parab_le_perp (mem_par.1 hp _)) (mem_unip.1 hg).2⟩
instance normal_unip : ((𝔉.unip hc R).subgroupOf (𝔉.par hc R)).Normal :=
  ⟨fun _ hn p => conj_mem_unip p.2 hn⟩
@[simp] theorem par_nil : (nil V).par hc R = ⊤ := by simp [par, nil]
@[simp] theorem unip_nil : (nil V).unip hc R = ⊥ :=
  eq_bot_iff.2 fun g hg => by simpa [nil, top] using (mem_unip.1 hg).2
variable {W : Submodule E V.V} (hW : IsIsotropic V W)
variable {𝔉 hc R} {R' : Type} [CommRing R'] [Algebra F R']
variable (𝔉 hc R) [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
theorem isClosed_par : IsClosed (𝔉.par hc R : Set (HA R hc.sig V.gram)) := by
  rw [par, Subgroup.coe_iInf]; exact isClosed_iInter fun _ => isClosed_parab _
theorem isClosed_unip : IsClosed (𝔉.unip hc R : Set (HA R hc.sig V.gram)) := by
  convert (isClosed_iInter fun i => isClosed_trivOn (hc := hc) (R := R) (𝔉.le_succ i)).inter (isClosed_trivOn 𝔉.iso) using 1
  ext g
  simpa using mem_unip
end Points
section Places
open GlobalTheory.AdelicU
variable (hc : CMData F E)
instance : LocallyCompactSpace (𝔉.par hc (AF F)) :=
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  (𝔉.isClosed_par hc _).locallyCompactSpace
instance : LocallyCompactSpace (𝔉.unip hc (AF F)) :=
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  (𝔉.isClosed_unip hc _).locallyCompactSpace
instance (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (𝔉.par hc (Fv F v)) :=
  (𝔉.isClosed_par hc _).locallyCompactSpace
instance (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (𝔉.unip hc (Fv F v)) :=
  (𝔉.isClosed_unip hc _).locallyCompactSpace
variable {𝔉 hc} {g : GAd hc.sig V.gram}
end Places
end IsoFlag
section Witt
variable (V : HSpace E)
def wittIndex : ℕ := sSup {d | ∃ W : Submodule E V.V, W ≤ perp V W ∧ Module.finrank E W = d}
variable {V}
end Witt
end GlobalTheory.Cusp
end


