-- Prove2me | Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarDensityConjUnitaryHermitianGroups
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarDensityConjUnitaryHermitianGroups
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:01:42.112629+00:00
-- url     : https://prove2.me/theorems/f3dadfbd-2d32-4dad-858e-6ffc3c2170c7
-- title:
--   Haar Density Conj Unitary Hermitian Groups
-- statement:
--   Definitions and structural lemmas for Haar Density Conj Unitary Hermitian Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarDensityConjUnitaryHermitianGroups.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.AdDens
abbrev EE (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin m × Bool)
def rl (m : ℕ) : Matrix (Fin m) (Fin m) ℂ ≃ₗ[ℝ] EE m where
  toFun X := (WithLp.equiv 2 _).symm (realifyFun X)
  invFun := unrealify
  map_add' X Y := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun]
  map_smul' t X := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun]
  left_inv X := by
    ext i j; apply Complex.ext <;> simp [realifyFun, unrealify]
  right_inv x := by
    ext ⟨i, j, b⟩; cases b <;> simp [realifyFun, unrealify]
theorem rl_symm {m : ℕ} (x : EE m) : (rl m).symm x = unrealify x := rfl
def cj {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : EE m →ₗ[ℝ] EE m where
  toFun x := rl m (A * unrealify x * B)
  map_add' x y := by rw [← rl_symm, ← rl_symm, ← rl_symm, map_add, Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' t x := by
    rw [← rl_symm, ← rl_symm, map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl
theorem cj_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (x : EE m) : cj A B x = rl m (A * unrealify x * B) := rfl
theorem unrealify_rl {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : unrealify (rl m X) = X := by rw [← rl_symm]; exact (rl m).symm_apply_apply X
theorem rl_unrealify {m : ℕ} (x : EE m) : rl m (unrealify x) = x := by rw [← rl_symm]; exact (rl m).apply_symm_apply x
theorem cj_cj {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (h : A * B = 1) (x : EE m) : cj A B (cj B A x) = x := by
  rw [cj_apply, cj_apply, unrealify_rl,
    show A * (B * unrealify x * A) * B = (A * B) * unrealify x * (A * B) by simp only [Matrix.mul_assoc],
    h, Matrix.one_mul, Matrix.mul_one, rl_unrealify]
theorem mem_UH_conj {m : ℕ} {H H' A B : Matrix (Fin m) (Fin m) ℂ} (hAB : B * A = 1) (h : Bᴴ * H' * B = H)
    {g : Matrix (Fin m) (Fin m) ℂ} (hg : g ∈ UH H') : A * g * B ∈ UH H := by
  change Bᴴ * H' * B = H at h
  change gᴴ * H' * g = H' at hg
  show (A * g * B)ᴴ * H * (A * g * B) = H
  rw [← h]
  calc (A * g * B)ᴴ * (Bᴴ * H' * B) * (A * g * B) = Bᴴ * (gᴴ * ((B * A)ᴴ * H' * (B * A)) * g) * B := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * H' * B := by rw [hAB, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hg]
theorem exp_cj {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hAB : A * B = 1) (X : Matrix (Fin m) (Fin m) ℂ) :
    NormedSpace.exp (A * X * B) = A * NormedSpace.exp X * B := by
  have hB : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
  subst hB
  exact Matrix.exp_conj A X ((Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse hAB))
theorem cj_mem {m : ℕ} {H H' A B : Matrix (Fin m) (Fin m) ℂ} (hAB : A * B = 1) (h : Bᴴ * H' * B = H)
    {x : EE m} (hx : x ∈ lieE (UH H')) : cj A B x ∈ lieE (UH H) := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  have hsub : (lieE (UH H')).map (cj A B) ≤ lieE (UH H) := by
    rw [lieE, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨A * X * B, fun t => ?_, ?_⟩
    · have := mem_UH_conj hBA h (hX t)
      rwa [← exp_cj hAB, Matrix.mul_smul, Matrix.smul_mul] at this
    · change rl m (A * X * B) = cj A B (rl m X)
      rw [cj_apply, unrealify_rl]
  exact hsub (Submodule.mem_map_of_mem hx)
def cjM {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hAB : A * B = 1) : PI.MtM m ≃ₜ PI.MtM m where
  toFun x := Matrix.of.symm (A * Matrix.of x * B)
  invFun x := Matrix.of.symm (B * Matrix.of x * A)
  left_inv x := by
    show B * (A * Matrix.of x * B) * A = Matrix.of x
    calc _ = (B * A) * Matrix.of x * (B * A) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_eq_one_comm.1 hAB]; simp
  right_inv x := by
    show A * (B * Matrix.of x * A) * B = Matrix.of x
    calc _ = (A * B) * Matrix.of x * (A * B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAB]; simp
  continuous_toFun := (continuous_const.matrix_mul (continuous_id (X := Matrix (Fin m) (Fin m) ℂ))).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul (continuous_id (X := Matrix (Fin m) (Fin m) ℂ))).matrix_mul continuous_const
def adL {m : ℕ} {H H' A B : Matrix (Fin m) (Fin m) ℂ} (hAB : A * B = 1) (h : Bᴴ * H' * B = H)
    (h' : Aᴴ * H * A = H') : lieE (UH H) ≃ₗ[ℝ] lieE (UH H') :=
  LinearEquiv.ofLinear ((cj B A).restrict fun _ hx => cj_mem (mul_eq_one_comm.1 hAB) h' hx)
    ((cj A B).restrict fun _ hx => cj_mem hAB h hx)
    (by ext1 x; exact Subtype.ext (cj_cj (mul_eq_one_comm.1 hAB) _))
    (by ext1 x; exact Subtype.ext (cj_cj hAB _))
end GlobalTheory.AdDens


