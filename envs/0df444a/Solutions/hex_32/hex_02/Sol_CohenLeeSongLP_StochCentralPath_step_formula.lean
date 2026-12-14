-- Prove2me | solution 1 for CohenLeeSongLP.StochCentralPath.step_formula
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:31:49.290383+00:00
-- url     : https://prove2.me/submissions/cc1b0c5d-bed9-4321-92b0-18c242299905

import Mathlib
import Definitions.hex_04.hex_f1.Def_CohenLeeSongLP_StochCentralPath_StochasticStep

open Matrix

open CohenLeeSongLP.StochCentralPath

namespace P2M_3202fbdf

lemma isUnit_of_rank_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (h : M.rank = d) :
    IsUnit M.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = d := h
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h3
  have h5 := LinearMap.ker_eq_bot.mp h4
  exact h5

lemma diag_sq {n : ℕ} (xb sb : Fin n → ℝ) (hxb : ∀ i, 0 < xb i) (hsb : ∀ i, 0 < sb i) :
    diagonal (fun i => Real.sqrt (xb i / sb i)) * diagonal (fun i => Real.sqrt (xb i / sb i))
      = diagonal (fun i => xb i / sb i) := by
  rw [diagonal_mul_diagonal]
  congr 1; funext i
  exact Real.mul_self_sqrt (div_nonneg (hxb i).le (hsb i).le)

lemma isUnit_M {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = d) (xb sb : Fin n → ℝ)
    (hxb : ∀ i, 0 < xb i) (hsb : ∀ i, 0 < sb i) :
    IsUnit (A * diagonal (fun i => xb i / sb i) * Aᵀ).det := by
  have hD : IsUnit (diagonal (fun i => Real.sqrt (xb i / sb i))).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (Real.sqrt_pos.mpr (div_pos (hxb i) (hsb i))).ne'
  have hM : A * diagonal (fun i => xb i / sb i) * Aᵀ
      = (A * diagonal (fun i => Real.sqrt (xb i / sb i)))
        * (A * diagonal (fun i => Real.sqrt (xb i / sb i)))ᵀ := by
    rw [transpose_mul, diagonal_transpose, ← diag_sq xb sb hxb hsb]
    simp only [Matrix.mul_assoc]
  apply isUnit_of_rank_eq
  rw [hM, rank_self_mul_transpose, rank_mul_eq_left_of_isUnit_det _ _ hD, hA]

end P2M_3202fbdf

namespace P2M_3202fbdf

lemma s1 (X S δ : ℝ) (hX : 0 < X) (hS : 0 < S) :
    X / Real.sqrt (X * S) * (δ / Real.sqrt (X * S)) = δ / S := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  field_simp

lemma s2 (X S δ p : ℝ) (hX : 0 < X) (hS : 0 < S) :
    X * (S / Real.sqrt (X * S) * p) + S * (δ / S - X / Real.sqrt (X * S) * p) = δ := by
  have hr : 0 < Real.sqrt (X * S) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

lemma s3 (X S : ℝ) (hX : 0 < X) (hS : 0 < S) : Real.sqrt (X / S) = X / Real.sqrt (X * S) := by
  have hx := Real.mul_self_sqrt hX.le
  have hpx : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hps : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  rw [Real.sqrt_div hX.le, Real.sqrt_mul hX.le]
  field_simp
  linear_combination hx

lemma s4 (X S : ℝ) (hX : 0 < X) (hS : 0 < S) :
    S / Real.sqrt (X * S) * Real.sqrt (X / S) = 1 := by
  have hx := Real.mul_self_sqrt hX.le
  have hs := Real.mul_self_sqrt hS.le
  have hpx : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hps : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  rw [Real.sqrt_div hX.le, Real.sqrt_mul hX.le]
  field_simp
  linear_combination (-1 : ℝ) * hs

lemma AD_P {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = d) (xb sb : Fin n → ℝ)
    (hxb : ∀ i, 0 < xb i) (hsb : ∀ i, 0 < sb i) :
    A * diagonal (fun i => Real.sqrt (xb i / sb i)) * projBar A xb sb
      = A * diagonal (fun i => Real.sqrt (xb i / sb i)) := by
  have hM := isUnit_M A hA xb sb hxb hsb
  unfold projBar
  calc A * diagonal (fun i => Real.sqrt (xb i / sb i)) *
        (diagonal (fun i => Real.sqrt (xb i / sb i)) * Aᵀ *
          (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹ * A *
          diagonal (fun i => Real.sqrt (xb i / sb i)))
      = (A * (diagonal (fun i => Real.sqrt (xb i / sb i)) *
          diagonal (fun i => Real.sqrt (xb i / sb i))) * Aᵀ) *
          (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹ *
          (A * diagonal (fun i => Real.sqrt (xb i / sb i))) := by
        simp only [Matrix.mul_assoc]
    _ = (A * diagonal (fun i => xb i / sb i) * Aᵀ) *
          (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹ *
          (A * diagonal (fun i => Real.sqrt (xb i / sb i))) := by
        rw [diag_sq xb sb hxb hsb]
    _ = A * diagonal (fun i => Real.sqrt (xb i / sb i)) := by
        rw [mul_nonsing_inv _ hM, Matrix.one_mul]

lemma P_sq {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = d) (xb sb : Fin n → ℝ)
    (hxb : ∀ i, 0 < xb i) (hsb : ∀ i, 0 < sb i) :
    projBar A xb sb * projBar A xb sb = projBar A xb sb := by
  have h := AD_P A hA xb sb hxb hsb
  have e : projBar A xb sb = (diagonal (fun i => Real.sqrt (xb i / sb i)) * Aᵀ *
      (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹) *
      (A * diagonal (fun i => Real.sqrt (xb i / sb i))) := by
    unfold projBar; simp only [Matrix.mul_assoc]
  calc projBar A xb sb * projBar A xb sb
      = ((diagonal (fun i => Real.sqrt (xb i / sb i)) * Aᵀ *
          (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹) *
        (A * diagonal (fun i => Real.sqrt (xb i / sb i)))) * projBar A xb sb := by
        rw [← e]
    _ = (diagonal (fun i => Real.sqrt (xb i / sb i)) * Aᵀ *
          (A * diagonal (fun i => xb i / sb i) * Aᵀ)⁻¹) *
        ((A * diagonal (fun i => Real.sqrt (xb i / sb i))) * projBar A xb sb) := by
        rw [Matrix.mul_assoc]
    _ = projBar A xb sb := by rw [h, ← e]

lemma P_transpose {n d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (xb sb : Fin n → ℝ) :
    (projBar A xb sb)ᵀ = projBar A xb sb := by
  unfold projBar
  simp only [transpose_mul, transpose_nonsing_inv, diagonal_transpose, transpose_transpose,
    Matrix.mul_assoc]

end P2M_3202fbdf

theorem solution {n d : ℕ} (hn : 10 ≤ n) (A : Matrix (Fin d) (Fin n) ℝ) (hA : A.rank = d)
    (x s v : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hv : ∀ i, 0 < v i)
    (εmp : ℝ) (hεmp : 0 < εmp ∧ εmp ≤ 1 / 40000)
    (hw : ApproxVec εmp (fun i => x i / s i) v)
    (δ : Fin n → ℝ) :
    stepX A x s v δ =
      (diagonal (fun i => xbar x s v i / Real.sqrt (xbar x s v i * sbar x s v i)) *
        (1 - projBar A (xbar x s v) (sbar x s v)) *
        diagonal (fun i => 1 / Real.sqrt (xbar x s v i * sbar x s v i))) *ᵥ δ ∧
    stepS A x s v δ =
      (diagonal (fun i => sbar x s v i / Real.sqrt (xbar x s v i * sbar x s v i)) *
        projBar A (xbar x s v) (sbar x s v) *
        diagonal (fun i => 1 / Real.sqrt (xbar x s v i * sbar x s v i))) *ᵥ δ ∧
    (∃ δy : Fin d → ℝ,
      (∀ i, xbar x s v i * stepS A x s v δ i + sbar x s v i * stepX A x s v δ i = δ i) ∧
      A *ᵥ stepX A x s v δ = 0 ∧
      Aᵀ *ᵥ δy + stepS A x s v δ = 0) ∧
    projBar A (xbar x s v) (sbar x s v) * projBar A (xbar x s v) (sbar x s v) =
      projBar A (xbar x s v) (sbar x s v) ∧
    (projBar A (xbar x s v) (sbar x s v))ᵀ = projBar A (xbar x s v) (sbar x s v) := by
  have hxb : ∀ i, 0 < xbar x s v i := fun i =>
    mul_pos (hx i) (Real.sqrt_pos.mpr (div_pos (hv i) (div_pos (hx i) (hs i))))
  have hsb : ∀ i, 0 < sbar x s v i := fun i =>
    mul_pos (hs i) (Real.sqrt_pos.mpr (div_pos (div_pos (hx i) (hs i)) (hv i)))
  -- abbreviations
  generalize hXB : xbar x s v = xb at hxb
  generalize hSB : sbar x s v = sb at hsb
  have hstepX : ∀ i, stepX A x s v δ i = δ i / sb i - xb i / Real.sqrt (xb i * sb i) *
      (projBar A xb sb *ᵥ (fun j => δ j / Real.sqrt (xb j * sb j))) i := by
    intro i; rw [← hXB, ← hSB]; rfl
  have hstepS : ∀ i, stepS A x s v δ i = sb i / Real.sqrt (xb i * sb i) *
      (projBar A xb sb *ᵥ (fun j => δ j / Real.sqrt (xb j * sb j))) i := by
    intro i; rw [← hXB, ← hSB]; rfl
  set u : Fin n → ℝ := fun j => δ j / Real.sqrt (xb j * sb j) with hu
  set P := projBar A xb sb with hP
  set D := diagonal (fun i => Real.sqrt (xb i / sb i)) with hD
  -- scalar identities
  have ha : ∀ i, 0 < Real.sqrt (xb i) := fun i => Real.sqrt_pos.mpr (hxb i)
  have hb : ∀ i, 0 < Real.sqrt (sb i) := fun i => Real.sqrt_pos.mpr (hsb i)
  have hr : ∀ i, Real.sqrt (xb i * sb i) = Real.sqrt (xb i) * Real.sqrt (sb i) :=
    fun i => Real.sqrt_mul (hxb i).le _
  have hc : ∀ i, Real.sqrt (xb i / sb i) = Real.sqrt (xb i) / Real.sqrt (sb i) :=
    fun i => Real.sqrt_div (hxb i).le _
  have hxa : ∀ i, xb i = Real.sqrt (xb i) * Real.sqrt (xb i) :=
    fun i => (Real.mul_self_sqrt (hxb i).le).symm
  have hsa : ∀ i, sb i = Real.sqrt (sb i) * Real.sqrt (sb i) :=
    fun i => (Real.mul_self_sqrt (hsb i).le).symm
  have hdu : diagonal (fun i => 1 / Real.sqrt (xb i * sb i)) *ᵥ δ = u := by
    ext j; rw [mulVec_diagonal]; simp only [hu]; ring
  refine ⟨?_, ?_, ?_, P2M_3202fbdf.P_sq A hA xb sb hxb hsb, P2M_3202fbdf.P_transpose A xb sb⟩
  · ext i
    rw [← mulVec_mulVec, ← mulVec_mulVec, hdu, mulVec_diagonal, sub_mulVec, one_mulVec,
      Pi.sub_apply, hstepX, mul_sub]
    congr 1
    exact (P2M_3202fbdf.s1 (xb i) (sb i) (δ i) (hxb i) (hsb i)).symm
  · ext i
    rw [← mulVec_mulVec, ← mulVec_mulVec, hdu, mulVec_diagonal, hstepS]
  · set M := A * diagonal (fun i => xb i / sb i) * Aᵀ with hM
    refine ⟨-((M⁻¹ * A * D) *ᵥ u), ?_, ?_, ?_⟩
    · intro i
      rw [hstepS, hstepX]
      exact P2M_3202fbdf.s2 _ _ _ _ (hxb i) (hsb i)
    · have hX : stepX A x s v δ = D *ᵥ (u - P *ᵥ u) := by
        ext i
        rw [hD, mulVec_diagonal, hstepX, Pi.sub_apply, mul_sub,
          P2M_3202fbdf.s3 _ _ (hxb i) (hsb i)]
        congr 1
        exact (P2M_3202fbdf.s1 (xb i) (sb i) (δ i) (hxb i) (hsb i)).symm
      rw [hX, mulVec_mulVec, mulVec_sub, mulVec_mulVec, hD, hP,
        P2M_3202fbdf.AD_P A hA xb sb hxb hsb, sub_self]
    · have hPu : P *ᵥ u = D *ᵥ (Aᵀ *ᵥ ((M⁻¹ * A * D) *ᵥ u)) := by
        rw [mulVec_mulVec, mulVec_mulVec, hP, hD, hM]
        unfold projBar
        simp only [Matrix.mul_assoc]
      have hS : stepS A x s v δ = Aᵀ *ᵥ ((M⁻¹ * A * D) *ᵥ u) := by
        ext i
        rw [hstepS, hPu, hD, mulVec_diagonal, ← mul_assoc,
          P2M_3202fbdf.s4 _ _ (hxb i) (hsb i), one_mul]
      rw [hS, mulVec_neg, neg_add_cancel]
