-- Prove2me | Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmStar
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmStar
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:39:20.118963+00:00
-- url     : https://prove2.me/theorems/7dcd63c2-9a89-55ee-a028-e19af6f67932
-- title:
--   Is Aut Fun Sm Star
-- statement:
--   Definitions and structural lemmas for Is Aut Fun Sm Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsAutFunSmStar.lean

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_3d.hex_15.Thm_GlobalTheory_MultMem_linOn_Rder
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_12.hex_f7.Thm_GlobalTheory_SmoothForms_hasLog_of_isLieData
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct ContDiff
namespace GlobalTheory.ConjMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
section OnePlace
variable {n : ℕ}
def MAlg (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ
def LieM (J : Matrix (Fin n) (Fin n) ℂ) : Type := (lieU J).toSubmodule
section Inst1
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
instance : NormedRing (MAlg n) := inferInstanceAs (NormedRing (Matrix (Fin n) (Fin n) ℂ))
instance : NormedAlgebra ℝ (MAlg n) := inferInstanceAs (NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ))
instance : FiniteDimensional ℝ (MAlg n) := inferInstanceAs (FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ))
end Inst1
section Inst2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
instance (J : Matrix (Fin n) (Fin n) ℂ) : NormedAddCommGroup (LieM J) :=
  inferInstanceAs (NormedAddCommGroup (lieU J).toSubmodule)
instance (J : Matrix (Fin n) (Fin n) ℂ) : NormedSpace ℝ (LieM J) :=
  inferInstanceAs (NormedSpace ℝ (lieU J).toSubmodule)
end Inst2
def MAlg.mat (X : MAlg n) : Matrix (Fin n) (Fin n) ℂ := X
variable (J : Matrix (Fin n) (Fin n) ℂ)
def sigM : MAlg n →ₗ[ℝ] MAlg n where
  toFun X := (J⁻¹ * X.matᴴ * J : Matrix (Fin n) (Fin n) ℂ)
  map_add' X Y := by
    have : J⁻¹ * (X.mat + Y.mat)ᴴ * J = J⁻¹ * X.matᴴ * J + J⁻¹ * Y.matᴴ * J := by
      rw [conjTranspose_add, mul_add, add_mul]
    exact this
  map_smul' c X := by
    have : J⁻¹ * (c • X.mat)ᴴ * J = c • (J⁻¹ * X.matᴴ * J) := by
      rw [conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc]
    exact this
def jM : LieM J →ₗ[ℝ] MAlg n where
  toFun X := X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mul_mem_UH {a b : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ Formalism.QuantumDeterminants.UH J) (hb : b ∈ Formalism.QuantumDeterminants.UH J) :
    a * b ∈ Formalism.QuantumDeterminants.UH J := by
  change _ * _ * _ = _ at ha hb ⊢
  rw [conjTranspose_mul]
  calc bᴴ * aᴴ * J * (a * b) = bᴴ * (aᴴ * J * a) * b := by simp only [mul_assoc]
    _ = J := by rw [ha, hb]
theorem one_mem_UH : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Formalism.QuantumDeterminants.UH J := by
  change _ * _ * _ = _
  simp
def UG : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ where
  carrier := {u | u.1 ∈ Formalism.QuantumDeterminants.UH J}
  one_mem' := one_mem_UH J
  mul_mem' := fun ha hb => mul_mem_UH J ha hb
  inv_mem' := fun {u} hu => by
    change _ * _ * _ = _ at hu ⊢
    conv_lhs => rw [← hu]
    calc (u⁻¹).1ᴴ * (u.1ᴴ * J * u.1) * (u⁻¹).1 = (u.1 * (u⁻¹).1)ᴴ * J * (u.1 * (u⁻¹).1) := by
          rw [conjTranspose_mul]; simp only [mul_assoc]
      _ = J := by simp
variable {J}
theorem isUnit_of_UH (hJ : IsUnit J.det) {a : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ Formalism.QuantumDeterminants.UH J) : IsUnit a := by
  change _ * _ * _ = _ at ha
  rw [isUnit_iff_isUnit_det]
  have := congrArg det ha
  rw [det_mul] at this
  exact isUnit_of_mul_isUnit_right (this ▸ hJ)
open Classical in

def secM (hJ : IsUnit J.det) (a : MAlg n) : UG J :=
  if h : a.mat ∈ Formalism.QuantumDeterminants.UH J then ⟨(isUnit_of_UH hJ h).unit, h⟩ else 1
theorem secM_val (hJ : IsUnit J.det) {a : MAlg n} (h : a.mat ∈ Formalism.QuantumDeterminants.UH J) : (secM hJ a).1.1 = a.mat := by
  rw [secM, dif_pos h]; rfl
theorem unit_iffM (h : IsUnit J.det) (u : MAlg n) : sigM J u * u = 1 ↔ u.mat ∈ Formalism.QuantumDeterminants.UH J := by
  change J⁻¹ * u.matᴴ * J * u.mat = 1 ↔ u.matᴴ * J * u.mat = J
  constructor
  · intro h1
    have := congrArg (J * ·) h1
    simpa only [← mul_assoc, mul_nonsing_inv _ h, one_mul, mul_one] using this
  · intro h1
    rw [mul_assoc, mul_assoc, ← mul_assoc u.matᴴ, h1, nonsing_inv_mul _ h]
theorem isLieDataM (hH : Jᴴ = J) (hJ : IsUnit J.det) : IsLieData (sigM J) (jM J) (secM hJ) := by
  have anti : ∀ a b, sigM J (a * b) = sigM J b * sigM J a := fun a b => by
    change _ * (a.mat * b.mat)ᴴ * _ = (_ * b.matᴴ * _) * (_ * a.matᴴ * _)
    rw [conjTranspose_mul]
    simp only [mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hJ]
  refine ⟨anti, ?_, fun a => ?_, fun X Y h => Subtype.ext h, fun X => ⟨fun h => ?_, ?_⟩, fun a b ha hb => ?_⟩
  · change J⁻¹ * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * J = 1
    rw [conjTranspose_one, mul_one, nonsing_inv_mul _ hJ]
  · change J⁻¹ * (J⁻¹ * a.matᴴ * J)ᴴ * J = a.mat
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hH]
    simp only [mul_assoc]
    rw [nonsing_inv_mul_cancel_left _ _ hJ, nonsing_inv_mul _ hJ, mul_one]
  · refine ⟨⟨X.mat, ?_⟩, rfl⟩
    have h1 : J⁻¹ * X.matᴴ * J = -X.mat := h
    change X.matᴴ * J + J * X.mat = 0
    rw [← mul_nonsing_inv_cancel_left _ (X.matᴴ * J) hJ, ← mul_assoc J⁻¹, h1, mul_neg, neg_add_cancel]
  · rintro ⟨Y, rfl⟩
    have h1 : Y.1ᴴ * J + J * Y.1 = 0 := Y.2
    change J⁻¹ * Y.1ᴴ * J = -Y.1
    rw [mul_assoc, eq_neg_of_add_eq_zero_left h1, mul_neg, nonsing_inv_mul_cancel_left _ _ hJ]
  · rw [unit_iffM hJ] at ha hb
    have hab : (a * b).mat ∈ Formalism.QuantumDeterminants.UH J := mul_mem_UH J ha hb
    refine Subtype.ext (Units.ext ?_)
    change _ = (secM hJ a).1.1 * (secM hJ b).1.1
    rw [secM_val hJ ha, secM_val hJ hb, secM_val hJ hab]
    rfl
theorem expMap_val (hJ : IsUnit J.det) (X : LieM J) (t : ℝ) :
    (expMap (jM J) (secM hJ) (t • X)).1.1 = NormedSpace.exp (t • X.1) :=
  secM_val hJ (GlobalTheory.SmoothAutCheck.exp_mem_UH hJ X.2 t)
def toL (X : lieU J) : LieM J := ⟨X.1, X.2⟩
end OnePlace
variable {D : D7} (θ : InfFam D) (V : HSp D)
def realMon : Submonoid (GA D V) :=
  Submonoid.closure {y | ∃ τ, ∃ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), y = atTau θ V τ g}
def homFun : Submodule ℂ (GA D V → ℂ) where
  carrier := {F | ∀ y ∈ realMon θ V, ∀ τ x, F (x * atTau θ V τ 1 * y) = F (x * y) ∧
    ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ g' ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ),
      F (x * atTau θ V τ g * atTau θ V τ g' * y) = F (x * atTau θ V τ (g * g') * y)}
  zero_mem' := fun _ _ _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩
  add_mem' := fun h h' y hy τ x => ⟨by rw [Pi.add_apply, Pi.add_apply, (h y hy τ x).1, (h' y hy τ x).1],
    fun g hg g' hg' => by rw [Pi.add_apply, Pi.add_apply, (h y hy τ x).2 g hg g' hg', (h' y hy τ x).2 g hg g' hg']⟩
  smul_mem' := fun c _ h y hy τ x => ⟨by rw [Pi.smul_apply, Pi.smul_apply, (h y hy τ x).1],
    fun g hg g' hg' => by rw [Pi.smul_apply, Pi.smul_apply, (h y hy τ x).2 g hg g' hg']⟩
def goodFun : Submodule ℂ (GA D V → ℂ) := GlobalTheory.MultMem.smFun θ V ⊓ homFun θ V
variable {θ V}
theorem atTau_mem {τ : D.what₂.Tau} {g : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) :
    atTau θ V τ g ∈ realMon θ V := Submonoid.subset_closure ⟨τ, g, hg, rfl⟩
theorem oneP_mem {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) (t : ℝ) :
    oneP θ V τ X t ∈ realMon θ V :=
  atTau_mem (GlobalTheory.SmoothAutCheck.exp_mem_UH (GlobalTheory.SmoothAutCheck.gramAt_unit V τ) hX t)
theorem Rder_mem {τ : D.what₂.Tau} {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ)
    {F : GA D V → ℂ} (hF : F ∈ goodFun θ V) : Rder θ V τ X F ∈ goodFun θ V := by
  refine ⟨(GlobalTheory.MultMem.linOn_Rder hX).1 F hF.1, fun y hy τ' x => ⟨?_, fun g hg g' hg' => ?_⟩⟩
  · unfold Rder
    congr 1
    funext t
    have := (hF.2 _ (mul_mem hy (oneP_mem hX t)) τ' x).1
    simpa only [mul_assoc] using this
  · unfold Rder
    congr 1
    funext t
    have := (hF.2 _ (mul_mem hy (oneP_mem hX t)) τ' x).2 g hg g' hg'
    simpa only [mul_assoc] using this
variable (θ V) in

def rho (τ : D.what₂.Tau) (X : lieU (gramAt D V τ)) : Module.End ℂ (goodFun θ V) where
  toFun F := ⟨Rder θ V τ X.1 F.1, Rder_mem X.2 F.2⟩
  map_add' F F' := Subtype.ext ((GlobalTheory.MultMem.linOn_Rder X.2).2.1 _ F.2.1 _ F'.2.1)
  map_smul' c F := Subtype.ext ((GlobalTheory.MultMem.linOn_Rder X.2).2.2 c _ F.2.1)
theorem hom_list {F : GA D V → ℂ} (hF : F ∈ homFun θ V) (τ : D.what₂.Tau) (x : GA D V) (l : List (UG (gramAt D V τ))) :
    ∀ g : UG (gramAt D V τ), F (x * atTau θ V τ (g * l.prod).1.1) =
      F (x * atTau θ V τ g.1.1 * (l.map fun u => atTau θ V τ u.1.1).prod) := by
  induction l with
  | nil => intro g; simp
  | cons a l ih =>
    intro g
    rw [List.prod_cons, ← mul_assoc, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    refine ((hF _ (list_prod_mem fun z hz => ?_) τ x).2 _ g.2 _ a.2).symm
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
    exact atTau_mem u.2
theorem lieData (τ : D.what₂.Tau) :
    IsLieData (sigM (gramAt D V τ)) (jM (gramAt D V τ)) (secM (GlobalTheory.SmoothAutCheck.gramAt_unit V τ)) :=
  isLieDataM (GlobalTheory.SmoothAutCheck.gramAt_herm V τ) _
theorem hasLogAt (τ : D.what₂.Tau) : HasLog (sigM (gramAt D V τ)) (jM (gramAt D V τ)) :=
  GlobalTheory.SmoothForms.hasLog_of_isLieData _ _ _ _ _ _ (lieData τ)
theorem loc_sm (τ : D.what₂.Tau) (x : GA D V) (F : goodFun θ V) :
    Sm (expMap (jM (gramAt D V τ)) (secM (GlobalTheory.SmoothAutCheck.gramAt_unit V τ)))
      fun u : UG (gramAt D V τ) => F.1 (x * atTau θ V τ u.1.1) := by
  refine (GlobalTheory.SmoothForms.SecondKind.main _ _ _ _ _ _ (lieData (V := V) τ) (hasLogAt τ) Set.univ (by simp) _).2
    fun k Y _ g => ?_
  have := F.2.1 k (fun _ => τ) (fun i => (Y i).1) (fun i => (Y i).2) (x * atTau θ V τ g.1.1)
  convert this using 2 with t
  rw [hom_list F.2.2, List.map_ofFn]
  simp only [Function.comp_def, expMap_val]
  rfl
def loc (τ : D.what₂.Tau) (x : GA D V) :
    goodFun θ V →ₗ[ℂ] smSub (expMap (jM (gramAt D V τ)) (secM (GlobalTheory.SmoothAutCheck.gramAt_unit V τ))) where
  toFun F := ⟨fun u => F.1 (x * atTau θ V τ u.1.1), loc_sm τ x F⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem star_mem_good {F : GA D V → ℂ} (hF : F ∈ goodFun θ V) : star F ∈ goodFun θ V :=
  ⟨fun k τs Xs hX g => Complex.conjCLE.contDiff.comp (hF.1 k τs Xs hX g),
    fun y hy τ x => ⟨congrArg star (hF.2 y hy τ x).1, fun g hg g' hg' => congrArg star ((hF.2 y hy τ x).2 g hg g' hg')⟩⟩
variable (θ V) in

def conjG : goodFun θ V →ₗ⋆[ℂ] goodFun θ V where
  toFun F := ⟨star F.1, star_mem_good F.2⟩
  map_add' F F' := Subtype.ext (star_add _ _)
  map_smul' c F := Subtype.ext (star_smul c F.1)
theorem conjG_conjG (F : goodFun θ V) : conjG θ V (conjG θ V F) = F := Subtype.ext (star_star _)
variable (θ V) in

def kappa : Module.End ℂ (goodFun θ V) →+* Module.End ℂ (goodFun θ V) where
  toFun a := (conjG θ V).comp (a.comp (conjG θ V))
  map_one' := LinearMap.ext conjG_conjG
  map_mul' a b := LinearMap.ext fun F => by simp [conjG_conjG]
  map_zero' := by simp
  map_add' a b := LinearMap.ext fun F => by simp
end GlobalTheory.ConjMult
end


