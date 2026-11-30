-- Prove2me | Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:05:19.348296+00:00
-- url     : https://prove2.me/theorems/2032c1f7-ced1-5649-bca1-fd77783b4556
-- title:
--   Exists Sigma List
-- statement:
--   Definitions and structural lemmas for Exists Sigma List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsSigmaList.lean

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpDataStatement
import Definitions.hex_b6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKindStatement
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpanStatement
import Definitions.hex_d8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRepStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebraStatement
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjectiveStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlacesStatement
import Definitions.hex_09.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPowStatement
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeightStatement
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFiniteCosetsAdelicUnitaryBoundedDenominatoStatement
import Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBoundStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCMStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ShortLatticeVectorBoundedSizeOfOrthogonalFrameStatement
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVectorStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalFrameOfAnisotropicFiniteLengthsStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c6.hex_ee.Thm_GlobalTheory_SmoothForms_derOp_add
import Theorems.hex_00.hex_c8.Thm_GlobalTheory_SmoothForms_derOp_bracket
import Theorems.hex_35.hex_ed.Thm_GlobalTheory_SmoothForms_derOp_smul
import Theorems.hex_d3.hex_7c.Thm_GlobalTheory_T_exists_envelopingAlgHom_unitaryLieAlgebra
import Theorems.hex_70.hex_a2.Thm_GlobalTheory_T_hasSmoothLogNearOne_of_isUnitaryLieExpData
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct ContDiff
namespace GlobalTheory.SmoothForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
def AlgInf (V : HSp D) : Type := D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ
def LieN (V : HSp D) : Type := ∀ τ : D.what₂.Tau, (lieU (gramAt D V τ)).toSubmodule
section Inst1
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
instance (V : HSp D) : NormedRing (AlgInf V) :=
  inferInstanceAs (NormedRing (D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ))
instance (V : HSp D) : NormedAlgebra ℝ (AlgInf V) :=
  inferInstanceAs (NormedAlgebra ℝ (D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ))
instance (V : HSp D) : FiniteDimensional ℝ (AlgInf V) :=
  inferInstanceAs (FiniteDimensional ℝ (D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ))
end Inst1
section Inst2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
instance (V : HSp D) : NormedAddCommGroup (LieN V) :=
  inferInstanceAs (NormedAddCommGroup (∀ τ : D.what₂.Tau, (lieU (gramAt D V τ)).toSubmodule))
instance (V : HSp D) : NormedSpace ℝ (LieN V) :=
  inferInstanceAs (NormedSpace ℝ (∀ τ : D.what₂.Tau, (lieU (gramAt D V τ)).toSubmodule))
end Inst2
def sigInf (V : HSp D) : AlgInf V →ₗ[ℝ] AlgInf V where
  toFun X := fun τ => (gramAt D V τ)⁻¹ * (X τ)ᴴ * gramAt D V τ
  map_add' X Y := funext fun τ => by
    change _ * (X τ + Y τ)ᴴ * _ = _ * (X τ)ᴴ * _ + _ * (Y τ)ᴴ * _
    rw [conjTranspose_add, mul_add, add_mul]
  map_smul' c X := funext fun τ => by
    change _ * (c • X τ)ᴴ * _ = c • (_ * (X τ)ᴴ * _)
    rw [conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc]
def jInf (V : HSp D) : LieN V →ₗ[ℝ] AlgInf V where
  toFun X := fun τ => (X τ).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
open Classical in

def secInf (V : HSp D) (u : AlgInf V) : GA D V :=
  if h : ∃ g ∈ GinfC V, ∀ τ, infMat D.sp.cm.sig V.gram (θ τ) g = u τ then h.choose else 1
def expInf (V : HSp D) : LieN V → GA D V := expMap (jInf V) (secInf θ V)
variable {θ} {V : HSp D}
theorem unit_iff (R : RealPoints θ V) (u : AlgInf V) :
    sigInf V u * u = 1 ↔ ∀ τ, u τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
  refine funext_iff.trans (forall_congr' fun τ => ?_)
  change (gramAt D V τ)⁻¹ * (u τ)ᴴ * gramAt D V τ * u τ = 1 ↔ (u τ)ᴴ * gramAt D V τ * u τ = gramAt D V τ
  have h := (R.1 τ).2
  constructor
  · intro h1
    have := congrArg (gramAt D V τ * ·) h1
    simpa only [← mul_assoc, mul_nonsing_inv _ h, one_mul, mul_one] using this
  · intro h1
    rw [mul_assoc, mul_assoc, ← mul_assoc (u τ)ᴴ, h1, nonsing_inv_mul _ h]
theorem secInf_spec (R : RealPoints θ V) {u : AlgInf V} (hu : sigInf V u * u = 1) :
    secInf θ V u ∈ GinfC V ∧ ∀ τ, infMat D.sp.cm.sig V.gram (θ τ) (secInf θ V u) = u τ := by
  have h := R.2.1 u ((unit_iff R u).1 hu)
  rw [secInf, dif_pos h]
  exact h.choose_spec
theorem isLieData (R : RealPoints θ V) : IsLieData (sigInf V) (jInf V) (secInf θ V) := by
  have anti : ∀ a b, sigInf V (a * b) = sigInf V b * sigInf V a := fun a b => funext fun τ => by
    change _ * (a τ * b τ)ᴴ * _ = (_ * (b τ)ᴴ * _) * (_ * (a τ)ᴴ * _)
    rw [conjTranspose_mul]
    simp only [mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ (R.1 τ).2]
  refine ⟨anti, funext fun τ => ?_, fun a => funext fun τ => ?_,
    fun X Y h => funext fun τ => Subtype.ext (congrFun h τ), fun X => ⟨fun h => ?_, ?_⟩, fun a b ha hb => ?_⟩
  · change (gramAt D V τ)⁻¹ * (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ = 1
    rw [conjTranspose_one, mul_one, nonsing_inv_mul _ (R.1 τ).2]
  · change _ * (_ * (a τ)ᴴ * _)ᴴ * _ = a τ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, (R.1 τ).1]
    simp only [mul_assoc]
    rw [nonsing_inv_mul_cancel_left _ _ (R.1 τ).2, nonsing_inv_mul _ (R.1 τ).2, mul_one]
  · refine ⟨fun τ => ⟨X τ, ?_⟩, rfl⟩
    have h1 : (gramAt D V τ)⁻¹ * (X τ)ᴴ * gramAt D V τ = -X τ := congrFun h τ
    change (X τ)ᴴ * gramAt D V τ + gramAt D V τ * X τ = 0
    rw [← mul_nonsing_inv_cancel_left _ ((X τ)ᴴ * gramAt D V τ) (R.1 τ).2, ← mul_assoc (gramAt D V τ)⁻¹, h1, mul_neg,
      neg_add_cancel]
  · rintro ⟨Y, rfl⟩
    funext τ
    have h1 : (Y τ).1ᴴ * gramAt D V τ + gramAt D V τ * (Y τ).1 = 0 := (Y τ).2
    change _ * (Y τ).1ᴴ * _ = -(Y τ).1
    rw [mul_assoc, eq_neg_of_add_eq_zero_left h1, mul_neg, nonsing_inv_mul_cancel_left _ _ (R.1 τ).2]
  · have hab : sigInf V (a * b) * (a * b) = 1 := by
      rw [anti, mul_assoc, ← mul_assoc (sigInf V a), ha, one_mul, hb]
    refine R.2.2.1 _ (secInf_spec R hab).1 _ (mul_mem (secInf_spec R ha).1 (secInf_spec R hb).1) fun τ => ?_
    rw [R.2.2.2.1, (secInf_spec R hab).2, (secInf_spec R ha).2, (secInf_spec R hb).2]
    rfl
theorem hasLog (R : RealPoints θ V) : HasLog (sigInf V) (jInf V) := GlobalTheory.T.hasSmoothLogNearOne_of_isUnitaryLieExpData _ _ _ _ _ _ (isLieData R)
abbrev SmF (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) : Submodule ℂ (GA D V → ℂ) :=
  smSub (expMap (jInf V) (secInf θ V))
def opInf (R : RealPoints θ V) (X : LieInf V) : Module.End ℂ (SmF θ V) := derOp (isLieData R) (hasLog R) X
theorem opInf_add (R : RealPoints θ V) (X Y : LieInf V) : opInf R (X + Y) = opInf R X + opInf R Y :=
  derOp_add (isLieData R) (hasLog R) X Y
theorem opAt_add (R : RealPoints θ V) (τ : D.what₂.Tau) (X Y : LieAt V τ) :
    opInf R (atPlace V τ (X + Y)) = opInf R (atPlace V τ X) + opInf R (atPlace V τ Y) := by
  classical
  rw [← opInf_add, atPlace, Pi.single_add]; rfl
theorem opAt_smul (R : RealPoints θ V) (τ : D.what₂.Tau) (c : ℝ) (X : LieAt V τ) :
    opInf R (atPlace V τ (c • X)) = (c : ℂ) • opInf R (atPlace V τ X) := by
  classical
  rw [atPlace, Pi.single_smul]; exact derOp_smul (isLieData R) (hasLog R) c _
theorem opAt_bracket (R : RealPoints θ V) (τ : D.what₂.Tau) (X Y Z : LieAt V τ) (h : Z.1 = X.1 * Y.1 - Y.1 * X.1) :
    opInf R (atPlace V τ Z) = opInf R (atPlace V τ X) * opInf R (atPlace V τ Y) -
      opInf R (atPlace V τ Y) * opInf R (atPlace V τ X) := by
  classical
  refine derOp_bracket (isLieData R) (hasLog R) _ _ _ (funext fun τ' => ?_)
  change (atPlace V τ Z τ').1 = (atPlace V τ X τ').1 * (atPlace V τ Y τ').1 - (atPlace V τ Y τ').1 * (atPlace V τ X τ').1
  by_cases c : τ' = τ
  · subst c; simpa [atPlace] using h
  · simp [atPlace, Pi.single_eq_of_ne c]
theorem exists_envRep (R : RealPoints θ V) (τ : D.what₂.Tau) : ∃ π : EnvAt V τ →ₐ[ℂ] Module.End ℂ (SmF θ V),
    ∀ X, π (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) = opInf R (atPlace V τ X) :=
  GlobalTheory.T.exists_envelopingAlgHom_unitaryLieAlgebra _ _ _ (fun X => opInf R (atPlace V τ X)) (opAt_add R τ) (opAt_smul R τ) (opAt_bracket R τ)
def envRep (R : RealPoints θ V) (τ : D.what₂.Tau) : EnvAt V τ →ₐ[ℂ] Module.End ℂ (SmF θ V) := (exists_envRep R τ).choose
variable {X : ThetaX D}
end GlobalTheory.SmoothForms
end


