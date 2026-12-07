-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:16:37.994438+00:00
-- url     : https://prove2.me/submissions/0ac8fadb-0545-43f1-9b43-68fc171a0e8c

import Mathlib
import Definitions.hex_ad.hex_46.Def_MPBSelect_Supplement_KRR

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 8 (closed-form kernel-ridge predictive mean; corrected: `2κ Σ` in (32)).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 8,
p.28, equation (32).

For a positive-definite kernel represented by its canonical Hilbert feature vectors, the
predictive-mean vector of any minimizer of (31) is exactly
`β 1 + Kᵀ (K + 2κ Σ)⁻¹ (μ - β 1)`.

**Formalization Note** The page prints `κ Σ_{i,n}` in (32); that is false for (31) as printed
(see `krrClosedForm`: `B = 1`, `K = λ = N = κ = μ = 1`, `β = 0` gives `1/3`, not `1/2`). The
e-companion proof drops the factor `1/2` of the GNLLL weight `N/(2λ²)`; the closed form of (31) has
`2κ Σ_{i,n}`. -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B) (i : Fin k)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (feature : Fin B → H) (N : Fin B → ℕ) (hN : ∀ b, 0 < N b)
    (μvec : Fin B → ℝ) (β κ : ℝ) (hκ : 0 < κ) (g : H)
    (hg : IsKRRMinimizer P i feature N μvec β κ g) :
    predictiveMean feature β g = krrClosedForm P i feature N μvec β κ := by
      classical
      have hlam : ∀ b, P.lam i b ≠ 0 := fun b => (P.lam_pos i b).ne'
      have hNr : ∀ b, (N b : ℝ) ≠ 0 := fun b => by exact_mod_cast (hN b).ne'
      set w : Fin B → ℝ := fun b => (N b : ℝ) / (2 * P.lam i b ^ 2) with hw
      set e : Fin B → ℝ := fun b => μvec b - inner ℝ (feature b) g - β with he
      have hwpos : ∀ b, 0 < w b := fun b => by
        simp only [hw]; have := P.lam_pos i b; have := hN b; positivity
      have hexp : ∀ (h : H) (t : ℝ), krrObjective P i feature N μvec β κ (g + t • h) =
          krrObjective P i feature N μvec β κ g
          + t * (∑ b, (-2 * w b * e b * inner ℝ (feature b) h) + 2 * κ * inner ℝ g h)
          + t ^ 2 * (∑ b, w b * (inner ℝ (feature b) h) ^ 2 + κ * ‖h‖ ^ 2) := by
        intro h t
        have hn : ‖g + t • h‖ ^ 2 = ‖g‖ ^ 2 + 2 * t * inner ℝ g h + t ^ 2 * ‖h‖ ^ 2 := by
          rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
        have hs : ∑ b, (N b : ℝ) / (2 * P.lam i b ^ 2) *
              (μvec b - inner ℝ (feature b) (g + t • h) - β) ^ 2
            = ∑ b, (N b : ℝ) / (2 * P.lam i b ^ 2) * (μvec b - inner ℝ (feature b) g - β) ^ 2
              + t * ∑ b, (-2 * w b * e b * inner ℝ (feature b) h)
              + t ^ 2 * ∑ b, w b * (inner ℝ (feature b) h) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [hw, he, inner_add_right, inner_smul_right]; ring
        unfold krrObjective
        rw [hs, hn]; ring
      have hfoc : ∀ h : H, ∑ b, w b * e b * inner ℝ (feature b) h = κ * inner ℝ g h := by
        intro h
        set L := (∑ b, (-2 * w b * e b * inner ℝ (feature b) h) + 2 * κ * inner ℝ g h) with hL
        set Q := (∑ b, w b * (inner ℝ (feature b) h) ^ 2 + κ * ‖h‖ ^ 2) with hQ
        have hQ0 : 0 ≤ Q :=
          add_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hwpos b).le (sq_nonneg _))
            (mul_nonneg hκ.le (sq_nonneg _))
        have key := hg (g + (-L / (Q + 1)) • h)
        rw [hexp] at key
        have hQ1 : 0 < Q + 1 := by linarith
        have h1 : 0 ≤ (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q := by linarith
        have h2 : (-L / (Q + 1)) * L + (-L / (Q + 1)) ^ 2 * Q = -(L ^ 2 / (Q + 1) ^ 2) := by
          field_simp; ring
        rw [h2] at h1
        have h3 : 0 ≤ L ^ 2 / (Q + 1) ^ 2 := by positivity
        have h4 : L ^ 2 / (Q + 1) ^ 2 = 0 := by linarith
        rw [div_eq_zero_iff] at h4
        have hL0 : L = 0 := by
          rcases h4 with h4 | h4
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
          · exfalso; have : (0:ℝ) < (Q + 1) ^ 2 := by positivity
            linarith
        have h5 : ∑ b, (-2 * w b * e b * inner ℝ (feature b) h)
            = -2 * ∑ b, w b * e b * inner ℝ (feature b) h := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [hL, h5] at hL0
        linarith
      set α : Fin B → ℝ := fun c => w c * e c / κ with hα
      have hKα : ∀ b, (Matrix.mulVec (kernelMatrix feature) α) b = inner ℝ (feature b) g := by
        intro b
        have := hfoc (feature b)
        simp only [Matrix.mulVec, dotProduct, kernelMatrix]
        calc ∑ c, inner ℝ (feature b) (feature c) * α c
            = (∑ c, w c * e c * inner ℝ (feature c) (feature b)) / κ := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [real_inner_comm]; simp only [hα]; ring
          _ = κ * inner ℝ g (feature b) / κ := by rw [this]
          _ = inner ℝ (feature b) g := by rw [real_inner_comm]; field_simp
      set M := kernelMatrix feature + (2 * κ) • samplingVariance P i N with hM
      have hMα : Matrix.mulVec M α = fun b => μvec b - β := by
        ext b
        rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, samplingVariance]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hKα, Matrix.mulVec_diagonal]
        simp only [hα, hw, he]
        have := hlam b; have := hNr b
        field_simp; ring
      have hMpd : M.PosDef := by
        have hS : (2 * κ) • samplingVariance P i N
            = Matrix.diagonal fun b => 2 * κ * (P.lam i b ^ 2 / (N b : ℝ)) := by
          ext a c
          simp only [samplingVariance, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
          split_ifs <;> simp
        have hD : (Matrix.diagonal fun b => 2 * κ * (P.lam i b ^ 2 / (N b : ℝ))).PosDef := by
          rw [Matrix.posDef_diagonal_iff]
          intro b; have := P.lam_pos i b; have := hN b; positivity
        have hK : (kernelMatrix feature).PosSemidef := by
          exact Matrix.posSemidef_gram ℝ feature
        rw [hM, hS]
        exact Matrix.PosDef.posSemidef_add hK hD
      have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMpd.isUnit
      have hinv : Matrix.mulVec M⁻¹ (fun c => μvec c - β) = α := by
        rw [← hMα, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
      have hKT : (kernelMatrix feature).transpose = kernelMatrix feature := by
        ext a b; simp only [Matrix.transpose_apply, kernelMatrix]; exact real_inner_comm _ _
      funext b
      show β + inner ℝ (feature b) g = β + (Matrix.mulVec ((kernelMatrix feature).transpose * M⁻¹) (fun c => μvec c - β)) b
      rw [← Matrix.mulVec_mulVec, hinv, hKT, hKα]
