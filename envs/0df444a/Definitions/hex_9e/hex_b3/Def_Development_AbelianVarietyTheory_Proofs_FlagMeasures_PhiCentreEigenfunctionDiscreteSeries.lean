-- Prove2me | Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:23:47.822238+00:00
-- url     : https://prove2.me/theorems/9eb32341-7c7f-5d6b-95ab-ce83ee1a2849
-- title:
--   Phi Centre Eigenfunction Discrete Series
-- statement:
--   Definitions and structural lemmas for Phi Centre Eigenfunction Discrete Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhiCentreEigenfunctionDiscreteSeries.lean

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
namespace GlobalTheory.PhiEigenfun
variable {n : ℕ}
section Linfty
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end Linfty
section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def holSpace (U : Set E) : Submodule ℂ (E → ℂ) where
  carrier := {F | AnalyticOnNhd ℂ F U ∧ ∀ z ∉ U, F z = 0}
  add_mem' := fun hF hG => ⟨hF.1.add hG.1, fun z hz => by simp [hF.2 z hz, hG.2 z hz]⟩
  zero_mem' := ⟨analyticOnNhd_const, fun _ _ => rfl⟩
  smul_mem' := fun c F hF => ⟨fun z hz => (hF.1 z hz).const_smul, fun z hz => by simp [hF.2 z hz]⟩
lemma hol_ext {U : Set E} {F G : holSpace U} (h : ∀ z ∈ U, F.1 z = G.1 z) : F = G := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ U
  · exact h z hz
  · rw [F.2.2 z hz, G.2.2 z hz]
def mk {U : Set E} (hU : IsOpen U) (F : E → ℂ) (hF : AnalyticOnNhd ℂ F U) : holSpace U :=
  ⟨U.indicator F, fun z hz => (hF z hz).congr
    (by filter_upwards [hU.mem_nhds hz] with y hy using (Set.indicator_of_mem hy F).symm),
    fun z hz => Set.indicator_of_notMem hz F⟩
variable [FiniteDimensional ℂ E]
lemma analytic_vec {F : E → ℂ} {z : E} (hF : AnalyticAt ℂ F z)
    (T : E →ₗ[ℂ] E) : AnalyticAt ℂ (fun y => fderiv ℂ F y (T y)) z := by
  have hB := (ContinuousLinearMap.apply ℂ ℂ : E →L[ℂ] (E →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt_bilinear (T z, fderiv ℂ F z)
  have hpair : AnalyticAt ℂ (fun y => (T y, fderiv ℂ F y)) z :=
    ((LinearMap.toContinuousLinearMap T).analyticAt z).prod hF.fderiv
  exact hB.comp_of_eq hpair rfl
def vec {U : Set E} (hU : IsOpen U) : (E →ₗ[ℂ] E) →ₗ[ℂ] Module.End ℂ (holSpace U) :=
  LinearMap.mk₂ ℂ (fun T F => mk hU (fun y => fderiv ℂ F.1 y (T y)) fun z hz => analytic_vec (F.2.1 z hz) T)
    (fun X Y F => hol_ext fun z hz => by simp [mk, hz])
    (fun c X F => hol_ext fun z hz => by simp [mk, hz])
    (fun X F G => hol_ext fun z hz => by
      simp [mk, hz, fderiv_add (F.2.1 z hz).differentiableAt (G.2.1 z hz).differentiableAt])
    (fun c X F => hol_ext fun z hz => by
      simp [mk, hz, fderiv_const_smul (F.2.1 z hz).differentiableAt])
end General
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def der {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (holSpace U) :=
  vec hU ∘ₗ (LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).flip
lemma analytic_minor (k k' : Matrix (Fin n) (Fin n) ℂ) (l : ℕ) (hl : l ≤ n) (z : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticAt ℂ (fun y => leadMinor (k' * y * k) l hl) z := by
  have hco : ∀ x w : Fin n, AnalyticAt ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => y x w) z := fun x w =>
    ((ContinuousLinearMap.proj w).comp
      (ContinuousLinearMap.proj x : (Fin n → Fin n → ℂ) →L[ℂ] (Fin n → ℂ))).analyticAt z
  have hent : ∀ p q : Fin n, AnalyticAt ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => (k' * y * k) p q) z := by
    intro p q
    have H := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) Finset.univ (fun w _ =>
      (Finset.analyticAt_sum (𝕜 := ℂ) (c := z) Finset.univ
        (fun x _ => (analyticAt_const (v := k' p x)).mul (hco x w))).mul (analyticAt_const (v := k w q)))
    refine H.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [Matrix.mul_apply, Finset.sum_apply]
  unfold leadMinor
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  have H := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) Finset.univ (fun σ _ =>
    (analyticAt_const (v := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ))).mul
      (Finset.analyticAt_prod (c := z) Finset.univ fun i _ => hent (Fin.castLE hl (σ i)) (Fin.castLE hl i)))
  refine H.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [Finset.sum_apply, Finset.prod_apply]
lemma isOpen_conj (k k' : Matrix (Fin n) (Fin n) ℂ) : IsOpen {y | k' * y * k ∈ Omega n} := by
  have hset : {y | k' * y * k ∈ Omega n} =
      ⋂ i : Fin n, {y | leadMinor (k' * y * k) (i.val + 1) i.isLt ≠ 0} := by
    ext y; simp [Omega]
  rw [hset]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
    (continuous_iff_continuousAt.2 fun z => (analytic_minor k k' _ _ z).continuousAt) continuous_const
lemma analytic_Phi (lam : Fin n → ℝ) (k k' : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticOnNhd ℂ (fun y => Phi lam (k' * y * k)) {y | k' * y * k ∈ Omega n} := by
  intro z hz
  have hz' : ∀ i : Fin n, leadMinor (k' * z * k) (i.val + 1) i.isLt ≠ 0 := hz
  unfold Phi
  have H := Finset.analyticAt_prod (c := z) Finset.univ fun i _ =>
    (analytic_minor k k' (i.val + 1) i.isLt z).zpow (hz' i) (n := -(sInt lam i))
  refine H.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [Finset.prod_apply]
end GlobalTheory.PhiEigenfun


