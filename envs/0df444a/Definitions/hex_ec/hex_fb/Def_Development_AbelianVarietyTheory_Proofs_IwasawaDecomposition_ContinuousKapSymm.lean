-- Prove2me | Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:32:50.68824+00:00
-- url     : https://prove2.me/theorems/ecfb3bbd-177c-5344-9913-f0476464a01a
-- title:
--   Continuous Kap Symm
-- statement:
--   Definitions and structural lemmas for Continuous Kap Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousKapSymm.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_AutFunCounterexample_GA_ext
import Theorems.hex_8d.hex_19.Thm_GlobalTheory_AutFunCounterexample_gram_pull
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
def conjGen {A : Type} [CommRing A] {m n : ℕ} (P : Matrix (Fin m) (Fin n) A) (Q : Matrix (Fin n) (Fin m) A) (PQ : P * Q = 1)
    (QP : Q * P = 1) : Matrix (Fin n) (Fin n) A →* Matrix (Fin m) (Fin m) A where
  toFun x := P * x * Q
  map_one' := by rw [Matrix.mul_one, PQ]
  map_mul' x y := by
    have e : P * x * (Q * P) * (y * Q) = P * (x * y) * Q := by
      rw [QP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [← e]; simp only [Matrix.mul_assoc]
theorem conjGen_conjGen {A : Type} [CommRing A] {m n : ℕ} (P : Matrix (Fin m) (Fin n) A) (Q : Matrix (Fin n) (Fin m) A)
    (PQ : P * Q = 1) (QP : Q * P = 1) (x : Matrix (Fin n) (Fin n) A) : conjGen Q P QP PQ (conjGen P Q PQ QP x) = x := by
  show Q * (P * x * Q) * P = x
  calc _ = (Q * P) * x * (Q * P) := by simp only [Matrix.mul_assoc]
    _ = x := by rw [QP, Matrix.one_mul, Matrix.mul_one]
theorem unit_conj {A : Type} [CommRing A] {m n : ℕ} (σ : A →+* A) {J : Matrix (Fin n) (Fin n) A} {J' : Matrix (Fin m) (Fin m) A}
    {P : Matrix (Fin m) (Fin n) A} {Q : Matrix (Fin n) (Fin m) A} {g : Matrix (Fin n) (Fin n) A}
    (hP : cT σ P * J' * P = J) (hQ : cT σ Q * J * Q = J') (hg : cT σ g * J * g = J) :
    cT σ (P * g * Q) * J' * (P * g * Q) = J' := by
  calc _ = cT σ Q * (cT σ g * (cT σ P * J' * P) * g) * Q := by simp only [_root_.Formalism.UG.cT_mul, Matrix.mul_assoc]
    _ = J' := by rw [hP, hg, hQ]
theorem map_gram {A B : Type} [CommRing A] [CommRing B] {m n : ℕ} (ι : A →+* B) (σ : A →+* A) (s : B →+* B)
    (hs : ∀ x, s (ι x) = ι (σ x)) {J : Matrix (Fin n) (Fin n) A} {J' : Matrix (Fin m) (Fin m) A} {P : Matrix (Fin m) (Fin n) A}
    (h : cT σ P * J' * P = J) : cT s (P.map ι) * J'.map ι * P.map ι = J.map ι := by
  have e : cT s (P.map ι) = (cT σ P).map ι := by
    ext i j
    exact hs _
  rw [e, ← h, Matrix.map_mul, Matrix.map_mul]
structure IsoMat (V V' : HSp D) where

  P : Matrix (Fin V'.rank) (Fin V.rank) D.host.E

  Q : Matrix (Fin V.rank) (Fin V'.rank) D.host.E
  PQ : P * Q = 1
  QP : Q * P = 1
  gram : cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * V'.gram * P = V.gram
namespace IsoMat
def refl (V : HSp D) : IsoMat V V where
  P := 1
  Q := 1
  PQ := Matrix.one_mul 1
  QP := Matrix.one_mul 1
  gram := by rw [_root_.Formalism.UG.cT_one, Matrix.one_mul, Matrix.mul_one]
variable {V V' : HSp D} (I : IsoMat V V')
def symm : IsoMat V' V where
  P := I.Q
  Q := I.P
  PQ := I.QP
  QP := I.PQ
  gram := by
    have h : cT (D.sp.cm.sig : D.host.E →+* D.host.E) I.Q * cT (D.sp.cm.sig : D.host.E →+* D.host.E) I.P = 1 := by
      rw [← _root_.Formalism.UG.cT_mul, I.PQ, _root_.Formalism.UG.cT_one]
    rw [← I.gram]
    calc _ = (cT (D.sp.cm.sig : D.host.E →+* D.host.E) I.Q * cT (D.sp.cm.sig : D.host.E →+* D.host.E) I.P) * V'.gram * (I.P * I.Q) := by
          simp only [Matrix.mul_assoc]
      _ = V'.gram := by rw [h, I.PQ, Matrix.one_mul, Matrix.mul_one]
def ofEquiv (e : V.V ≃ₗ[D.host.E] V'.V) (he : HSpace.IsIsomEmb V V' e.toLinearMap) : IsoMat V V' where
  P := frameMat V' V e.toLinearMap
  Q := frameMat V V' e.symm.toLinearMap
  PQ := by
    unfold frameMat
    rw [← LinearMap.toMatrix_comp]
    simp
  QP := by
    unfold frameMat
    rw [← LinearMap.toMatrix_comp]
    simp
  gram := GlobalTheory.AutFunCounterexample.gram_pull V' V _ he
def aP : Matrix (Fin V'.rank) (Fin V.rank) (AE D) := I.P.map (incA D)
def aQ : Matrix (Fin V.rank) (Fin V'.rank) (AE D) := I.Q.map (incA D)
theorem aP_aQ : HMul.hMul I.aP I.aQ = (1 : Matrix _ _ (AE D)) := by
  rw [aP, aQ, ← Matrix.map_mul, I.PQ, Matrix.map_one _ (map_zero _) (map_one _)]
theorem aQ_aP : HMul.hMul I.aQ I.aP = (1 : Matrix _ _ (AE D)) := I.symm.aP_aQ
def conjM : Matrix (Fin V.rank) (Fin V.rank) (AE D) →* Matrix (Fin V'.rank) (Fin V'.rank) (AE D) :=
  conjGen I.aP I.aQ I.aP_aQ I.aQ_aP
def kapF (g : GA D V) : GA D V' :=
  (⟨Units.map I.conjM (matHom V g), unit_conj (sigR (AF D.host.F) D.sp.cm.sig)
    (map_gram (incA D) _ _ (fun _ => rfl) I.gram) (map_gram (incA D) _ _ (fun _ => rfl) I.symm.gram)
    (Subtype.property (show HR (AF D.host.F) D.sp.cm.sig V.gram from g))⟩ : HR (AF D.host.F) D.sp.cm.sig V'.gram)
theorem mat_kapF (g : GA D V) : (matHom V' (I.kapF g)).1 = I.conjM (matHom V g).1 := rfl
theorem kapF_mul (a b : GA D V) : I.kapF (a * b) = I.kapF a * I.kapF b :=
  GlobalTheory.AutFunCounterexample.GA_ext V' (by
    rw [map_mul (matHom V'), Units.val_mul, mat_kapF, mat_kapF, mat_kapF, map_mul, Units.val_mul, map_mul])
theorem kapF_symm (g : GA D V) : I.symm.kapF (I.kapF g) = g :=
  GlobalTheory.AutFunCounterexample.GA_ext V (conjGen_conjGen I.aP I.aQ I.aP_aQ I.aQ_aP _)
def kap : GA D V ≃* GA D V' where
  toFun := I.kapF
  invFun := I.symm.kapF
  left_inv := I.kapF_symm
  right_inv := I.symm.kapF_symm
  map_mul' := I.kapF_mul
def pT (τ : D.what₂.Tau) : Matrix (Fin V'.rank) (Fin V.rank) ℂ := I.P.map (tauE D τ)
def qT (τ : D.what₂.Tau) : Matrix (Fin V.rank) (Fin V'.rank) ℂ := I.Q.map (tauE D τ)
variable {θ : InfF D}
def adP (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) : Matrix (Fin V'.rank) (Fin V'.rank) ℂ := I.pT τ * X * I.qT τ
def tr (φ : GA D V → ℂ) : GA D V' → ℂ := fun h => φ (I.kap.symm h)
variable (S : HSp D)
def phi : WO S V ≃+ WO S V' where
  toFun x := HMul.hMul I.aP x
  invFun y := HMul.hMul I.aQ y
  left_inv x := by
    show HMul.hMul I.aQ (HMul.hMul I.aP x) = x
    rw [← Matrix.mul_assoc, I.aQ_aP, Matrix.one_mul]
  right_inv x := by
    show HMul.hMul I.aP (HMul.hMul I.aQ x) = x
    rw [← Matrix.mul_assoc, I.aP_aQ, Matrix.one_mul]
  map_add' x y := Matrix.mul_add _ _ _
def trW (f : WO S V → ℂ) : WO S V' → ℂ := fun w => f ((I.phi S).symm w)
theorem trW_symm_trW (f : WO S V → ℂ) : I.symm.trW S (I.trW S f) = f :=
  funext fun w => congrArg f ((I.phi S).symm_apply_apply w)
def trL : (WO S V → ℂ) →ₗ[ℂ] (WO S V' → ℂ) where
  toFun := I.trW S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def omT (om : GA D S × GA D V →* Module.End ℂ (WO S V → ℂ)) : GA D S × GA D V' →* Module.End ℂ (WO S V' → ℂ) where
  toFun p := I.trL S ∘ₗ om (p.1, I.kap.symm p.2) ∘ₗ I.symm.trL S
  map_one' := by
    have e : ((1 : GA D S × GA D V').1, I.kap.symm (1 : GA D S × GA D V').2) = (1 : GA D S × GA D V) := by simp
    rw [e, map_one]
    refine LinearMap.ext fun f => ?_
    exact I.symm.trW_symm_trW S f
  map_mul' p q := by
    refine LinearMap.ext fun f => ?_
    have e : ((p * q).1, I.kap.symm (p * q).2) = (p.1, I.kap.symm p.2) * (q.1, I.kap.symm q.2) := by simp
    rw [e, map_mul]
    show I.trW S (om _ (om _ (I.symm.trW S f))) = I.trW S (om _ (I.symm.trW S (I.trW S (om _ (I.symm.trW S f)))))
    rw [I.trW_symm_trW]
end IsoMat
end GlobalTheory.Mem.Isom
end


