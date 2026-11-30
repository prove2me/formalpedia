-- Prove2me | Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:59:18.347001+00:00
-- url     : https://prove2.me/theorems/fc181f3f-7cc8-560c-a174-c14b5da485ed
-- title:
--   Frames Meas
-- statement:
--   Definitions and structural lemmas for Frames Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesMeas.lean

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_65.hex_86.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mem_UH
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mul_tTi
import Theorems.hex_e4.hex_68.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_mul_tT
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
set_option linter.unusedVariables false
noncomputable section
namespace Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
def cA (k r : ℕ) (x : Mt k r) : Mt k r := fun i j => (tTi k r * Matrix.of x * tT k r) i j
def cAi (k r : ℕ) (x : Mt k r) : Mt k r := fun i j => (tT k r * Matrix.of x * tTi k r) i j
theorem of_cA (x : Mt k r) : Matrix.of (cA k r x) = tTi k r * Matrix.of x * tT k r := by ext i j; rfl
theorem of_cAi (x : Mt k r) : Matrix.of (cAi k r x) = tT k r * Matrix.of x * tTi k r := by ext i j; rfl
theorem conjI_conj (M : Mx k r) : tTi k r * (tT k r * M * tTi k r) * tT k r = M := by
  have h : tTi k r * (tT k r * M * tTi k r) * tT k r = (tTi k r * tT k r) * M * (tTi k r * tT k r) := by
    simp only [Matrix.mul_assoc]
  rw [h, tTi_mul_tT, Matrix.one_mul, Matrix.mul_one]
theorem conj_conjI (M : Mx k r) : tT k r * (tTi k r * M * tT k r) * tTi k r = M := by
  have h : tT k r * (tTi k r * M * tT k r) * tTi k r = (tT k r * tTi k r) * M * (tT k r * tTi k r) := by
    simp only [Matrix.mul_assoc]
  rw [h, tT_mul_tTi, Matrix.one_mul, Matrix.mul_one]
theorem cA_cAi (x : Mt k r) : cA k r (cAi k r x) = x := by
  funext i j
  show (tTi k r * Matrix.of (cAi k r x) * tT k r) i j = x i j
  rw [of_cAi, conjI_conj, Matrix.of_apply]
theorem cAi_cA (x : Mt k r) : cAi k r (cA k r x) = x := by
  funext i j
  show (tT k r * Matrix.of (cA k r x) * tTi k r) i j = x i j
  rw [of_cA, conj_conjI, Matrix.of_apply]
theorem continuous_cA : Continuous (cA k r) := by
  unfold cA
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem continuous_cAi : Continuous (cAi k r) := by
  unfold cAi
  simp only [Matrix.mul_apply, Matrix.of_apply]
  fun_prop
def cAE (k r : ℕ) : Mt k r ≃ᵐ Mt k r where
  toFun := cA k r
  invFun := cAi k r
  left_inv := cAi_cA
  right_inv := cA_cAi
  measurable_toFun := continuous_cA.measurable
  measurable_invFun := continuous_cAi.measurable
theorem conjI_delta {M : Mx k r} {i j : Fin (2 * r + k + 1)} (h : M i j = if i = j then 1 else 0) :
    (tTi k r * M * tT k r) i j = if i = j then 1 else 0 := by
  have hd : ∀ l, star (dT k r l) * dT k r l = 1 := fun l => by
    have h1 := congrFun (congrFun (tTi_mul_tT k r) l) l
    simpa [tTi, tT] using h1
  simp only [tTi, tT, Matrix.diagonal_mul, Matrix.mul_diagonal, h]
  split_ifs with hij
  · subst hij
    rw [mul_one]
    exact hd i
  · rw [mul_zero, zero_mul]
theorem conj_delta {M : Mx k r} {i j : Fin (2 * r + k + 1)} (h : M i j = if i = j then 1 else 0) :
    (tT k r * M * tTi k r) i j = if i = j then 1 else 0 := by
  have hd : ∀ l, dT k r l * star (dT k r l) = 1 := fun l => by
    have h1 := congrFun (congrFun (tT_mul_tTi k r) l) l
    simpa [tTi, tT] using h1
  simp only [tTi, tT, Matrix.diagonal_mul, Matrix.mul_diagonal, h]
  split_ifs with hij
  · subst hij
    rw [mul_one]
    exact hd i
  · rw [mul_zero, zero_mul]
theorem conjI_mem_UH {M : Mx k r} (h : M ∈ UH (Hpk k r)) : tTi k r * M * tT k r ∈ UH (Hpk k r) := by
  have hT : (tT k r)ᴴ * Hpk k r * tT k r = Hpk k r := tT_mem_UH k r
  have hTi : (tTi k r)ᴴ * Hpk k r * tTi k r = Hpk k r := by
    calc (tTi k r)ᴴ * Hpk k r * tTi k r = (tTi k r)ᴴ * ((tT k r)ᴴ * Hpk k r * tT k r) * tTi k r := by rw [hT]
      _ = (tT k r * tTi k r)ᴴ * Hpk k r * (tT k r * tTi k r) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [tT_mul_tTi, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hM : Mᴴ * Hpk k r * M = Hpk k r := h
  show (tTi k r * M * tT k r)ᴴ * Hpk k r * (tTi k r * M * tT k r) = Hpk k r
  calc (tTi k r * M * tT k r)ᴴ * Hpk k r * (tTi k r * M * tT k r)
      = (tT k r)ᴴ * (Mᴴ * ((tTi k r)ᴴ * Hpk k r * tTi k r) * M) * tT k r := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Hpk k r := by rw [hTi, hM, hT]
theorem conj_mem_UH {M : Mx k r} (h : M ∈ UH (Hpk k r)) : tT k r * M * tTi k r ∈ UH (Hpk k r) := by
  have hT : (tT k r)ᴴ * Hpk k r * tT k r = Hpk k r := tT_mem_UH k r
  have hTi : (tTi k r)ᴴ * Hpk k r * tTi k r = Hpk k r := by
    calc (tTi k r)ᴴ * Hpk k r * tTi k r = (tTi k r)ᴴ * ((tT k r)ᴴ * Hpk k r * tT k r) * tTi k r := by rw [hT]
      _ = (tT k r * tTi k r)ᴴ * Hpk k r * (tT k r * tTi k r) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [tT_mul_tTi, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hM : Mᴴ * Hpk k r * M = Hpk k r := h
  show (tT k r * M * tTi k r)ᴴ * Hpk k r * (tT k r * M * tTi k r) = Hpk k r
  calc (tT k r * M * tTi k r)ᴴ * Hpk k r * (tT k r * M * tTi k r)
      = (tTi k r)ᴴ * (Mᴴ * ((tT k r)ᴴ * Hpk k r * tT k r) * M) * tTi k r := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Hpk k r := by rw [hT, hM, hTi]
theorem conjI_mem_Nset {M : Mx k r} (h : M ∈ Nset k r) : tTi k r * M * tT k r ∈ Nset k r := ⟨conjI_mem_UH h.1, fun a i hai => conjI_delta (h.2.1 a i hai),
  fun i j h1 h2 h3 => conjI_delta (h.2.2 i j h1 h2 h3)⟩
theorem conj_mem_Nset {M : Mx k r} (h : M ∈ Nset k r) : tT k r * M * tTi k r ∈ Nset k r := ⟨conj_mem_UH h.1, fun a i hai => conj_delta (h.2.1 a i hai),
  fun i j h1 h2 h3 => conj_delta (h.2.2 i j h1 h2 h3)⟩
def uF (k r : ℕ) (i j : Fin (2 * r + k + 1)) : ℂ := star (dT k r i) * dT k r j
theorem dT_normSq (i : Fin (2 * r + k + 1)) : Complex.normSq (dT k r i) = 1 := by
  have h1 := congrFun (congrFun (tTi_mul_tT k r) i) i
  simp [tTi, tT] at h1
  rw [← Complex.normSq_eq_conj_mul_self] at h1
  exact_mod_cast h1
theorem uF_norm (i j : Fin (2 * r + k + 1)) : Complex.normSq (uF k r i j) = 1 := by
  rw [uF, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, dT_normSq, dT_normSq, one_mul]
def uE (k r : ℕ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) where
  toFun y := WithLp.toLp 2 (fun p => if p.2.2 then (uF k r p.1 p.2.1 * ⟨y (p.1, p.2.1, false), y (p.1, p.2.1, true)⟩).im
    else (uF k r p.1 p.2.1 * ⟨y (p.1, p.2.1, false), y (p.1, p.2.1, true)⟩).re)
  map_add' x y := by
    ext ⟨i, j, b⟩
    cases b <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
def uEI (k r : ℕ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) where
  toFun y := WithLp.toLp 2 (fun p => if p.2.2 then (star (uF k r p.1 p.2.1) * ⟨y (p.1, p.2.1, false), y (p.1, p.2.1, true)⟩).im
    else (star (uF k r p.1 p.2.1) * ⟨y (p.1, p.2.1, false), y (p.1, p.2.1, true)⟩).re)
  map_add' x y := by
    ext ⟨i, j, b⟩
    cases b <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
theorem unrealify_uE (y : EuclideanSpace ℝ (IxE k r)) :
    unrealify (uE k r y) = tTi k r * unrealify y * tT k r := by
  ext i j
  apply Complex.ext <;>
    simp [unrealify, uE, uF, tTi, tT, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.mul_re,
      Complex.mul_im] <;> ring
theorem unrealify_uEI (y : EuclideanSpace ℝ (IxE k r)) :
    unrealify (uEI k r y) = tT k r * unrealify y * tTi k r := by
  ext i j
  apply Complex.ext <;>
    simp [unrealify, uEI, uF, tTi, tT, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.mul_re,
      Complex.mul_im] <;> ring
theorem realify_unrealify (y : EuclideanSpace ℝ (IxE k r)) : (WithLp.equiv 2 _).symm (realifyFun (unrealify y)) = y := by
  ext ⟨i, j, b⟩
  cases b <;> simp [realifyFun, unrealify]
theorem uE_realify (X : Mx k r) :
    uE k r ((WithLp.equiv 2 _).symm (realifyFun X)) = (WithLp.equiv 2 _).symm (realifyFun (tTi k r * X * tT k r)) := by
  have ur : ∀ X : Mx k r, unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := fun X => by
    ext i j
    apply Complex.ext <;> simp [unrealify, realifyFun]
  have hinj : ∀ y y' : EuclideanSpace ℝ (IxE k r), unrealify y = unrealify y' → y = y' := fun y y' h => by
    rw [← realify_unrealify y, ← realify_unrealify y', h]
  apply hinj
  rw [unrealify_uE, ur, ur]
theorem uEI_realify (X : Mx k r) :
    uEI k r ((WithLp.equiv 2 _).symm (realifyFun X)) = (WithLp.equiv 2 _).symm (realifyFun (tT k r * X * tTi k r)) := by
  have ur : ∀ X : Mx k r, unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := fun X => by
    ext i j
    apply Complex.ext <;> simp [unrealify, realifyFun]
  have hinj : ∀ y y' : EuclideanSpace ℝ (IxE k r), unrealify y = unrealify y' → y = y' := fun y y' h => by
    rw [← realify_unrealify y, ← realify_unrealify y', h]
  apply hinj
  rw [unrealify_uEI, ur, ur]
theorem uE_uEI (y : EuclideanSpace ℝ (IxE k r)) : uE k r (uEI k r y) = y := by
  have ur : ∀ X : Mx k r, unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := fun X => by
    ext i j
    apply Complex.ext <;> simp [unrealify, realifyFun]
  have hinj : ∀ y y' : EuclideanSpace ℝ (IxE k r), unrealify y = unrealify y' → y = y' := fun y y' h => by
    rw [← realify_unrealify y, ← realify_unrealify y', h]
  apply hinj
  rw [unrealify_uE, unrealify_uEI, conjI_conj]
theorem uEI_uE (y : EuclideanSpace ℝ (IxE k r)) : uEI k r (uE k r y) = y := by
  have ur : ∀ X : Mx k r, unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := fun X => by
    ext i j
    apply Complex.ext <;> simp [unrealify, realifyFun]
  have hinj : ∀ y y' : EuclideanSpace ℝ (IxE k r), unrealify y = unrealify y' → y = y' := fun y y' h => by
    rw [← realify_unrealify y, ← realify_unrealify y', h]
  apply hinj
  rw [unrealify_uEI, unrealify_uE, conj_conjI]
theorem uE_norm_sq (y : EuclideanSpace ℝ (IxE k r)) : ‖uE k r y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hu := uF_norm (k := k) (r := r) i j
  rw [Complex.normSq_apply] at hu
  simp [uE, Real.norm_eq_abs, sq_abs, Complex.mul_re, Complex.mul_im]
  linear_combination (y (i, j, false) ^ 2 + y (i, j, true) ^ 2) * hu
theorem uE_norm (y : EuclideanSpace ℝ (IxE k r)) : ‖uE k r y‖ = ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (uE k r y)), uE_norm_sq, Real.sqrt_sq (norm_nonneg y)]
theorem exp_conjI (X : Mx k r) : NormedSpace.exp (tTi k r * X * tT k r) = tTi k r * NormedSpace.exp X * tT k r := by
  have hinv : (tTi k r)⁻¹ = tT k r := Matrix.inv_eq_left_inv (tT_mul_tTi k r)
  have hU : IsUnit (tTi k r) := ⟨⟨tTi k r, tT k r, tTi_mul_tT k r, tT_mul_tTi k r⟩, rfl⟩
  have h := Matrix.exp_conj (tTi k r) X hU
  rwa [hinv] at h
theorem exp_conj' (X : Mx k r) : NormedSpace.exp (tT k r * X * tTi k r) = tT k r * NormedSpace.exp X * tTi k r := by
  have hinv : (tT k r)⁻¹ = tTi k r := Matrix.inv_eq_left_inv (tTi_mul_tT k r)
  have hU : IsUnit (tT k r) := ⟨⟨tT k r, tTi k r, tT_mul_tTi k r, tTi_mul_tT k r⟩, rfl⟩
  have h := Matrix.exp_conj (tT k r) X hU
  rwa [hinv] at h
theorem conjI_mem_lieOf (X : Mx k r) (hX : X ∈ lieOf (Nset k r)) : tTi k r * X * tT k r ∈ lieOf (Nset k r) := by
  intro t
  show NormedSpace.exp ((t : ℂ) • (tTi k r * X * tT k r)) ∈ Nset k r
  have e : (t : ℂ) • (tTi k r * X * tT k r) = tTi k r * ((t : ℂ) • X) * tT k r := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, exp_conjI]
  exact conjI_mem_Nset (hX t)
theorem conj_mem_lieOf (X : Mx k r) (hX : X ∈ lieOf (Nset k r)) : tT k r * X * tTi k r ∈ lieOf (Nset k r) := by
  intro t
  show NormedSpace.exp ((t : ℂ) • (tT k r * X * tTi k r)) ∈ Nset k r
  have e : (t : ℂ) • (tT k r * X * tTi k r) = tT k r * ((t : ℂ) • X) * tTi k r := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, exp_conj']
  exact conj_mem_Nset (hX t)
theorem uE_mem : ∀ x ∈ lieE (Nset k r), uE k r x ∈ lieE (Nset k r) := by
  intro x hx
  unfold lieE at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨X, hX, rfl⟩ := hy
    show uE k r ((WithLp.equiv 2 _).symm (realifyFun X)) ∈ _
    rw [uE_realify]
    exact Submodule.subset_span ⟨_, conjI_mem_lieOf X hX, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
theorem uEI_mem : ∀ x ∈ lieE (Nset k r), uEI k r x ∈ lieE (Nset k r) := by
  intro x hx
  unfold lieE at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨X, hX, rfl⟩ := hy
    show uEI k r ((WithLp.equiv 2 _).symm (realifyFun X)) ∈ _
    rw [uEI_realify]
    exact Submodule.subset_span ⟨_, conj_mem_lieOf X hX, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
def uL (k r : ℕ) : lieE (Nset k r) ≃ₗᵢ[ℝ] lieE (Nset k r) where
  toLinearEquiv := LinearEquiv.ofLinear ((uE k r).restrict uE_mem) ((uEI k r).restrict uEI_mem)
    (LinearMap.ext fun x => Subtype.ext (uE_uEI _)) (LinearMap.ext fun x => Subtype.ext (uEI_uE _))
  norm_map' x := by
    show ‖((uE k r).restrict uE_mem x : EuclideanSpace ℝ (IxE k r))‖ = ‖(x : EuclideanSpace ℝ (IxE k r))‖
    rw [LinearMap.coe_restrict_apply]
    exact uE_norm _
def thP (k r : ℕ) : PairSp k r → PairSp k r :=
  Prod.map (Prod.map (cA k r) (cA k r)) (Prod.map (cA k r) (cA k r))
def thPI (k r : ℕ) : PairSp k r → PairSp k r :=
  Prod.map (Prod.map (cAi k r) (cAi k r)) (Prod.map (cAi k r) (cAi k r))
def thE (k r : ℕ) : PairSp k r ≃ᵐ PairSp k r where
  toFun := thP k r
  invFun := thPI k r
  left_inv := fun p => Prod.ext (Prod.ext (cAi_cA _) (cAi_cA _)) (Prod.ext (cAi_cA _) (cAi_cA _))
  right_inv := fun p => Prod.ext (Prod.ext (cA_cAi _) (cA_cAi _)) (Prod.ext (cA_cAi _) (cA_cAi _))
  measurable_toFun := (continuous_cA.measurable.prodMap continuous_cA.measurable).prodMap
    (continuous_cA.measurable.prodMap continuous_cA.measurable)
  measurable_invFun := (continuous_cAi.measurable.prodMap continuous_cAi.measurable).prodMap
    (continuous_cAi.measurable.prodMap continuous_cAi.measurable)
end Formalism.MainNotions.S.Pv.Frames
end


