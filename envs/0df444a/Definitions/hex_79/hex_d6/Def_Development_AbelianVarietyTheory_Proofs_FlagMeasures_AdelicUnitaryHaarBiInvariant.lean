-- Prove2me | Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:32:31.170235+00:00
-- url     : https://prove2.me/theorems/79d6c76a-6ad8-59d1-9343-dac756dc2962
-- title:
--   Adelic Unitary Haar Bi Invariant
-- statement:
--   Definitions and structural lemmas for Adelic Unitary Haar Bi Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicUnitaryHaarBiInvariant.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.AdelicUnimod
section Algebra
variable {B : Type} [CommRing B] {n : Type} [Fintype n] [DecidableEq n] {σ : B →+* B} {J M : Matrix n n B}
omit [DecidableEq n] in
theorem hform_eq (x y : n → B) : hform σ J x y = (σ ∘ x) ⬝ᵥ J *ᵥ y := by
  simp [hform, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
omit [DecidableEq n] in
theorem comp_mulVec (P : Matrix n n B) (x : n → B) : σ ∘ (P *ᵥ x) = P.map σ *ᵥ (σ ∘ x) := by
  funext i
  simp [mulVec, dotProduct]
omit [DecidableEq n] in
theorem hform_mulVec (P Q : Matrix n n B) (x y : n → B) :
    hform σ J (P *ᵥ x) (Q *ᵥ y) = hform σ (cT σ P * J * Q) x y := by
  rw [hform_eq, hform_eq, comp_mulVec, cT, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (_ᵀ),
    vecMul_transpose]
theorem hform_single (i j : n) : hform σ J (Pi.single i 1) (Pi.single j 1) = J i j := by
  have : σ ∘ (Pi.single i 1 : n → B) = Pi.single i 1 := by
    funext k
    by_cases h : k = i <;> simp [h]
  rw [hform_eq, this]
  simp
omit [DecidableEq n] in
theorem hform_sub_smul_left (x d y : n → B) (c : B) :
    hform σ J (x - c • d) y = hform σ J x y - σ c * hform σ J d y := by
  simp [hform, Finset.mul_sum, sub_mul, mul_assoc]
omit [DecidableEq n] in
theorem hform_sub_smul_right (x d y : n → B) (c : B) :
    hform σ J x (y - c • d) = hform σ J x y - c * hform σ J x d := by
  simp [hform, Finset.mul_sum, mul_sub, mul_left_comm]
omit [DecidableEq n] in
theorem hform_symm (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (x y : n → B) :
    σ (hform σ J x y) = hform σ J y x := by
  have : ∀ i j, σ (J i j) = J j i := fun i j => congrFun (congrFun hJ j) i
  simp only [hform, map_sum, map_mul, hσ, this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
abbrev mat (g : UJ σ J) : Matrix n n B := ((g : GL n B) : Matrix n n B)
theorem ext_mulVec {P Q : Matrix n n B} (h : ∀ x, P *ᵥ x = Q *ᵥ x) : P = Q := by
  ext i j
  simpa using congrFun (h (Pi.single j 1)) i
def reflMat (σ : B →+* B) (J : Matrix n n B) (d : n → B) (c : B) : Matrix n n B :=
  1 - c • vecMulVec d ((σ ∘ d) ᵥ* J)
theorem reflMat_mulVec (d : n → B) (c : B) (x : n → B) :
    reflMat σ J d c *ᵥ x = x - (c * hform σ J d x) • d := by
  rw [reflMat, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hform_eq, dotProduct_mulVec]
  funext i
  simp [mul_comm, mul_left_comm]
theorem reflMat_mul (d : n → B) {c c' : B} (hc : c + c' = c * c' * hform σ J d d) :
    reflMat σ J d c * reflMat σ J d c' = 1 := ext_mulVec fun x => by
  rw [← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, hform_sub_smul_right, one_mulVec]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-hform σ J d x * d i) * hc
def refl (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (d : n → B) (c : B)
    (hc : c + σ c = c * σ c * hform σ J d d) : UJ σ J :=
  ⟨⟨reflMat σ J d c, reflMat σ J d (σ c), reflMat_mul d hc,
    reflMat_mul d (by linear_combination hc)⟩, by
    show cT σ (reflMat σ J d c) * J * reflMat σ J d c = J
    ext i j
    rw [← hform_single (σ := σ) (J := _ * J * _), ← hform_mulVec, reflMat_mulVec, reflMat_mulVec, hform_sub_smul_left,
      hform_sub_smul_right, hform_sub_smul_right, map_mul, hform_symm hσ hJ, hform_single]
    linear_combination (-hform σ J d (Pi.single j 1) * hform σ J (Pi.single i 1) d) * hc⟩
def Generic (σ : B →+* B) : Prop :=
  ∀ q b : B, IsUnit q → σ q = q → ∃ u, u * σ u = 1 ∧ IsUnit (q - σ u * b) ∧ IsUnit (2 * q - σ u * b - u * σ b)
def Framed (σ : B →+* B) (J M : Matrix n n B) : Prop :=
  cT σ J = J ∧ (∃ (Q : Matrix n n B) (a : n → B), IsUnit Q ∧ (∀ i, IsUnit (a i)) ∧ cT σ Q * J * Q = diagonal a) ∧
    cT σ M * J * M = J.map σ ∧ M * M.map σ = 1
end Algebra
section Generic
variable {B : Type} [CommRing B] [Algebra ℚ B] [Finite (MaximalSpectrum B)]
end Generic
section Split
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
  {σ : A →+* A} {σ' : B →+* B} {J M : Matrix n n A}
omit [Fintype n] [DecidableEq n] in
theorem map_map_comm {π : A →+* B} (hπ : ∀ x, π (σ x) = σ' (π x)) (P : Matrix n n A) :
    (P.map σ).map π = (P.map π).map σ' := by
  ext i j
  simp [hπ]
omit [Fintype n] [DecidableEq n] in
theorem cT_map {π : A →+* B} (hπ : ∀ x, π (σ x) = σ' (π x)) (P : Matrix n n A) :
    (cT σ P).map π = cT σ' (P.map π) := by
  ext i j
  simp [cT, hπ]
theorem Framed.map {π : A →+* B} (hπ : ∀ x, π (σ x) = σ' (π x)) (h : Framed σ J M) :
    Framed σ' (J.map π) (M.map π) := by
  obtain ⟨hJ, ⟨Q, a, hQ, ha, hD⟩, hM, hM'⟩ := h
  refine ⟨by rw [← cT_map hπ, hJ], ⟨Q.map π, fun i => π (a i), hQ.map π.mapMatrix, fun i => (ha i).map π, ?_⟩,
    ?_, ?_⟩
  · rw [← cT_map hπ, ← Matrix.map_mul, ← Matrix.map_mul, hD, diagonal_map (map_zero π)]
  · rw [← cT_map hπ, ← Matrix.map_mul, ← Matrix.map_mul, hM, map_map_comm hπ]
  · rw [← map_map_comm hπ, ← Matrix.map_mul, hM', Matrix.map_one _ (map_zero π) (map_one π)]
end Split
section Haar
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
end Haar
section Involution
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {σ : A →+* A} {J M : Matrix n n A}
end Involution
section Adeles
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Adeles
end GlobalTheory.AdelicUnimod


