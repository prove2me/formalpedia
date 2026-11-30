-- Prove2me | Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:27.105655+00:00
-- url     : https://prove2.me/theorems/df7d6d80-d614-50bb-a07b-8f6af6b673d8
-- title:
--   Bridge CPX
-- statement:
--   Definitions and structural lemmas for Bridge CPX, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
namespace Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section PI
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [hB : BorelSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
end PI
section Vec
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def IsTest (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : Prop := ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ
theorem continuous_umat : Continuous (fun y : UJ ε => umat y) := (isClosedEmbeddingMatrix n ε).1.continuous
theorem umat_mem (y : UJ ε) : umat y ∈ UJset ε := y.2
theorem cont_orbit {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H) :
    Continuous (fun y : UJ ε => σ (umat y) w) :=
  (hσ.2.2 w).comp_continuous continuous_umat umat_mem
theorem test_comp_cs {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) :
    HasCompactSupport (fun y : UJ ε => Φ (umat y)) :=
  hΦ.2.comp_isClosedEmbedding (isClosedEmbeddingMatrix n ε).1
def vec (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H)
    (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : H :=
  ∫ y : UJ ε, Φ (umat y) • σ (umat y) w ∂(muG ε)
theorem vec_integrable {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) :
    Integrable (fun y : UJ ε => Φ (umat y) • σ (umat y) w) (muG ε) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hΦ.1.continuous.comp continuous_umat).smul (cont_orbit hσ w)
  · exact (test_comp_cs hΦ).smul_right
def ltr (a : Matrix (Fin n) (Fin n) ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun m => Φ (a * m)
variable [CompleteSpace H]
end Vec
section Bound
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Bound
section Der
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def lmulL (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ a)
def rmulL (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ a)
@[simp] theorem lmulL_apply (a m : Matrix (Fin n) (Fin n) ℂ) : lmulL a m = a * m := rfl
@[simp] theorem rmulL_apply (a m : Matrix (Fin n) (Fin n) ℂ) : rmulL a m = m * a := rfl
def der (Y : Matrix (Fin n) (Fin n) ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun m => fderiv ℝ Φ m (Y * m)
end Der
section DerVec
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
end DerVec
section Cls
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem test_add {Φ Φ' : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : IsTest Φ) (h' : IsTest Φ') : IsTest (Φ + Φ') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem test_smul {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ) (h : IsTest Φ) : IsTest (c • Φ) :=
  ⟨contDiff_const.smul h.1, h.2.smul_left⟩
theorem test_zero : IsTest (0 : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩
variable [CompleteSpace H]
def Vsub (ε : Fin n → Bool) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H) :
    Submodule ℂ H where
  carrier := {x | ∃ Φ, IsTest Φ ∧ x = vec ε σ w Φ}
  add_mem' := by
    rintro _ _ ⟨Φ, hΦ, rfl⟩ ⟨Φ', hΦ', rfl⟩
    refine ⟨Φ + Φ', test_add hΦ hΦ', ?_⟩
    unfold vec
    rw [← integral_add (vec_integrable hσ w hΦ) (vec_integrable hσ w hΦ')]
    congr 1
    funext y
    simp [add_smul]
  zero_mem' := ⟨0, test_zero, by simp [vec]⟩
  smul_mem' := by
    rintro c _ ⟨Φ, hΦ, rfl⟩
    refine ⟨c • Φ, test_smul c hΦ, ?_⟩
    unfold vec
    rw [← integral_smul]
    congr 1
    funext y
    simp [smul_smul]
end Cls
section Smooth
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def mulB (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) ≃ₗ[ℝ] _).toLinearMap.comp
      (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)))
@[simp] theorem mulB_apply (a b : Matrix (Fin n) (Fin n) ℂ) : mulB n a b = a * b := rfl
def sharpL (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Jm ε * pᴴ * Jm ε
      map_add' := fun p q => by simp [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r p => by
        simp [Matrix.conjTranspose_smul] }
@[simp] theorem sharpL_apply (p : Matrix (Fin n) (Fin n) ℂ) : sharpL ε p = Jm ε * pᴴ * Jm ε := rfl
@[reducible] def msM (n : ℕ) : MeasurableSpace (Matrix (Fin n) (Fin n) ℂ) := borel _
attribute [local instance] msM
local instance _p2m_local_instance_d64a1ba7b0_552 : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
local instance _p2m_local_instance_d64a1ba7b0_554 : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance _p2m_local_instance_d64a1ba7b0_555 : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℝ _
variable [CompleteSpace H]
end Smooth
section KAvg
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] msM
local instance _p2m_local_instance_d64a1ba7b0_631 : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance _p2m_local_instance_d64a1ba7b0_632 : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
local instance _p2m_local_instance_d64a1ba7b0_634 : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℝ _
def kconv (ε : Fin n → Bool) (e : KG ε → ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun m => ∫ k : KG ε, e k * Φ (sharpL ε (toMK k) * m) ∂(muK ε)
variable [CompleteSpace H]
theorem kavg_integrable {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    {e : KG ε → ℂ} (he : Continuous e) (v : H) :
    Integrable (fun k : KG ε => e k • σ (toMK k) v) (muK ε) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact he.smul ((cont_orbit hσ v).comp continuous_subtype_val)
  · exact HasCompactSupport.of_compactSpace _
def kavg {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    {e : KG ε → ℂ} (he : Continuous e) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ k : KG ε, e k • σ (toMK k) v ∂(muK ε)
      map_add' := fun v v' => by
        rw [← integral_add (kavg_integrable hσ he v) (kavg_integrable hσ he v')]
        congr 1; funext k; simp [smul_add]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        rw [← integral_smul]
        congr 1; funext k; simp [smul_comm c] }
    (∫ k : KG ε, ‖e k‖ ∂(muK ε))
    (fun v => by
      show ‖∫ k : KG ε, e k • σ (toMK k) v ∂(muK ε)‖ ≤ _
      refine le_trans (norm_integral_le_integral_norm _) ?_
      rw [← integral_mul_const]
      apply le_of_eq
      congr 1; funext k
      rw [norm_smul, hσ.2.1 _ (umat_mem (k : UJ ε))])
end KAvg
section Claim
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance _p2m_local_instance_d64a1ba7b0_789 : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℝ _
def AdmProjAt (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ x : H, IsKFin ε σ x → ∃ (e : KG ε → ℂ) (T : Submodule ℂ H), Continuous e ∧ FiniteDimensional ℂ T ∧
    (∀ v : H, ∫ k : KG ε, e k • σ (toMK k) v ∂(muK ε) ∈ T) ∧ ∫ k : KG ε, e k • σ (toMK k) x ∂(muK ε) = x
end Claim
section Model
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def cj (Pc g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := Pc * g * Pcᴴ
def IsCay (ε : Fin n → Bool) (Hm Pc : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Pc ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Pcᴴ * Jm ε * Pc = Hm
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def Cls (Hm Pc : Matrix (Fin n) (Fin n) ℂ) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (w : H) (F : Matrix (Fin n) (Fin n) ℂ → V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x' x : ι → H) (c : ι → V), (∀ i, x' i ∈ Vsub ε hσ w) ∧ (∀ i, x i ∈ Vsub ε hσ w) ∧
    ∀ g ∈ Formalism.QuantumDeterminants.UH Hm, F g = ∑ i, ⟪x' i, σ (cj Pc g) (x i)⟫_ℂ • c i
end Model
section Model2
open Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
def cjL (Pc : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (rmulL Pcᴴ).comp (lmulL Pc)
end Model2
section Sig
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
end Sig
section Final
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
def HCAdm : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ → AdmProjAt ε σ
def HCAdmDS : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ → AdmProjAt ε σ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Final
section Left
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
end Left
section PK
open Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData Formalism.BasicNotions
end PK
def eqImg {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : K → H →L[ℂ] H) (S : Submodule ℂ H) :
    Submodule ℂ H :=
  sSup {S' | ∃ Θ : S →ₗ[ℂ] H, (∀ (a : K) (v w : S), (w : H) = ρ a v → Θ w = ρ a (Θ v)) ∧ S' = LinearMap.range Θ}
def CompactProj : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : K → H →L[ℂ] H), ρ 1 = 1 → (∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) → (∀ a v, ‖ρ a v‖ = ‖v‖) →
    (∀ v, Continuous fun a => ρ a v) →
    ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → (∀ a, ∀ v ∈ S, ρ a v ∈ S) →
    ∃ e : K → ℂ, Continuous e ∧ (∀ x ∈ S, ∫ a, e a • ρ a x ∂μ = x) ∧ ∀ v, ∫ a, e a • ρ a v ∂μ ∈ eqImg ρ S
section CPproof
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (ρ : K → H →L[ℂ] H)
theorem cp_int {V : Type*} [NormedAddCommGroup V] {f : K → V} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
variable {ρ}
theorem integrable_coefficient_smul (hc : ∀ v, Continuous fun a => ρ a v) (x v y : H) :
    Integrable (fun a => ⟪ρ a x, y⟫_ℂ • ρ a v) μ :=
  cp_int μ (((hc x).inner continuous_const).smul (hc v))
def cpTheta (hc : ∀ v, Continuous fun a => ρ a v) (S : Submodule ℂ H) (x v : H) : S →ₗ[ℂ] H where
  toFun y := ∫ a, ⟪ρ a x, (y : H)⟫_ℂ • ρ a v ∂μ
  map_add' y y' := by
    rw [← integral_add (integrable_coefficient_smul μ hc x v y) (integrable_coefficient_smul μ hc x v y')]
    congr 1; funext a
    simp [add_smul]
  map_smul' c y := by
    simp only [RingHom.id_apply]
    rw [← integral_smul]
    congr 1; funext a
    simp [smul_smul]
end CPproof
section HC
def HCMult : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ →
    ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε σ S →
      FiniteDimensional ℂ (eqImg (fun k : KG ε => σ (toMK k)) S)
def HCMultDS : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ →
    ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε σ S →
      FiniteDimensional ℂ (eqImg (fun k : KG ε => σ (toMK k)) S)
end HC
section FromMult
open Formalism.MainNotions.PlaceDegreeData
end FromMult
section SmoothVec
open Formalism.MainNotions.BridgeLemma Formalism.BasicNotions
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] msM
local instance _p2m_local_instance_d64a1ba7b0_1756 : BorelSpace (Matrix (Fin n) (Fin n) ℂ) := ⟨rfl⟩
local instance _p2m_local_instance_d64a1ba7b0_1757 : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℂ))
local instance _p2m_local_instance_d64a1ba7b0_1759 : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℝ _
variable [CompleteSpace H]
end SmoothVec
section SmoothVecH
open Formalism.MainNotions.BridgeLemma Formalism.BasicNotions
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end SmoothVecH
end Formalism.MainNotions.BridgeCPX
end


