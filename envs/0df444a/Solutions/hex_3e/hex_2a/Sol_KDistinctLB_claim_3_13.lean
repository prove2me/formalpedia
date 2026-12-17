-- Prove2me | solution 1 for KDistinctLB.claim_3_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:21:29.684493+00:00
-- url     : https://prove2.me/submissions/db97df08-aff1-48e3-b23e-f8289146520b

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical

open KDistinctLB

namespace KD313

variable {n : ℕ}

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma zeta_eq_std (a : ZMod 2) : zeta 2 a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod 2) : zeta 2 (a + b) = zeta 2 a * zeta 2 b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod 2) : ‖zeta 2 a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod 2) : star (zeta 2 a) = zeta 2 (-a) := by
  have h1 : zeta 2 (-a) = (zeta 2 a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

/-- The pointwise product `conj(φ)·ψ`. -/
def B (φ ψ : EuclideanSpace ℂ (Inp n 2)) : EuclideanSpace ℂ (Inp n 2) :=
  WithLp.toLp 2 fun x => star (φ x) * ψ x

lemma supp_sub_card (σ ρ : Inp n 2) :
    (supp (σ - ρ)).card ≤ (supp σ).card + (supp ρ).card := by
  have hsub : supp (σ - ρ) ⊆ supp σ ∪ supp ρ := by
    intro i hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Pi.sub_apply] at hi ⊢
    by_contra h
    push Not at h
    apply hi
    rw [h.1, h.2, sub_zero]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma B_fourier (ρ σ : Inp n 2) :
    B (KDistinctLB.fourier ρ) (KDistinctLB.fourier σ) =
      ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) • KDistinctLB.fourier (σ - ρ) := by
  ext x
  simp only [B, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, KDistinctLB.fourier]
  have hs : star (((Real.sqrt (((2 : ℕ) : ℝ) ^ n))⁻¹ : ℂ)) =
      ((Real.sqrt (((2 : ℕ) : ℝ) ^ n))⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', hs, star_zeta]
  have : zeta 2 (-∑ i, ρ i * x i) * zeta 2 (∑ i, σ i * x i) =
      zeta 2 (∑ i, (σ - ρ) i * x i) := by
    rw [← zeta_add]
    congr 1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  push_cast
  rw [mul_mul_mul_comm, this]
  ring

lemma B_mem (T : ℕ) (φ ψ : EuclideanSpace ℂ (Inp n 2)) (hφ : φ ∈ Xle n 2 T)
    (hψ : ψ ∈ Xle n 2 T) : B φ ψ ∈ Xle n 2 (2 * T) := by
  -- first: basis vectors on the left
  have hbasis : ∀ ρ : Inp n 2, (supp ρ).card ≤ T → ∀ ψ ∈ Xle n 2 T,
      B (KDistinctLB.fourier ρ) ψ ∈ Xle n 2 (2 * T) := by
    intro ρ hρ ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, hσ, rfl⟩ := hx
      rw [B_fourier]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨σ - ρ, by have := supp_sub_card σ ρ; omega, rfl⟩
    | zero =>
      have : B (KDistinctLB.fourier ρ) 0 = 0 := by
        ext x
        simp [B]
      rw [this]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : B (KDistinctLB.fourier ρ) (x + y) =
          B (KDistinctLB.fourier ρ) x + B (KDistinctLB.fourier ρ) y := by
        ext z
        simp [B, mul_add]
      rw [this]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have : B (KDistinctLB.fourier ρ) (c • x) = c • B (KDistinctLB.fourier ρ) x := by
        ext z
        simp [B]
        ring
      rw [this]
      exact Submodule.smul_mem _ c hx
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ, hρ, rfl⟩ := hx
    exact hbasis ρ hρ ψ hψ
  | zero =>
    have : B 0 ψ = 0 := by
      ext x
      simp [B]
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : B (x + y) ψ = B x ψ + B y ψ := by
      ext z
      simp [B, add_mul]
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : B (c • x) ψ = star c • B x ψ := by
      ext z
      simp [B]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- The key orthogonality: `Σ_x θ(x) |φ(x)|² = 0` for `φ ∈ X_{≤T}`. -/
lemma theta_sum (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    (φ : EuclideanSpace ℂ (Inp n 2)) (hφ : φ ∈ Xle n 2 T) :
    ∑ x, θ x * ‖φ x‖ ^ 2 = 0 := by
  have h := hθ.2 (B φ φ) (B_mem T φ φ hφ hφ)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  have h2 : ∑ x, ((θ x * ‖φ x‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [B, realVec, PiLp.toLp_apply, WithLp.ofLp_toLp, Pi.star_apply]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.normSq_eq_conj_mul_self (z := φ x)]
    push_cast
    rw [Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [← Complex.ofReal_sum] at h2
  exact_mod_cast h2

end KD313

open KD313 in
theorem solution {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ) :
    (boolProblem θ (gOf θ)).IsACSub (1 / Real.sqrt 2)
      (Submodule.map (Matrix.toEuclideanLin (boolProblem θ (gOf θ)).Ups) (Xle n 2 T)) := by
  intro v hv ρ
  obtain ⟨φ, hφ, rfl⟩ := hv
  have hts := theta_sum T θ hθ φ hφ
  -- coordinates of `Υφ`
  have hcoord : ∀ y, Matrix.toEuclideanLin (boolProblem θ (gOf θ)).Ups φ y =
      ((Real.sqrt ((2 : ℝ) ^ n * |θ y|) : ℝ) : ℂ) * φ y := by
    intro y
    show app (boolProblem θ (gOf θ)).Ups φ y = _
    rw [app_apply, Finset.sum_eq_single y]
    · simp [HiddenProblem.Ups, boolProblem]
    · intro b _ hb
      simp [HiddenProblem.Ups, boolProblem, Ne.symm hb]
    · simp
  set w := Matrix.toEuclideanLin (boolProblem θ (gOf θ)).Ups φ with hw
  have hnorm_sq : ∀ u : EuclideanSpace ℂ (Inp n 2), ‖u‖ ^ 2 = ∑ y, ‖u y‖ ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  have hcoord_sq : ∀ y, ‖w y‖ ^ 2 = (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) := by
    intro y
    rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    ring
  have hM : ‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ ^ 2 =
      ∑ y, if ρ = gOf θ y then (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) else 0 := by
    rw [hnorm_sq]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [HiddenProblem.Mrho, app_apply, Finset.sum_eq_single y]
    · by_cases h : ρ = gOf θ y
      · have h' : (boolProblem θ (gOf θ)).correct ((boolProblem θ (gOf θ)).typ y) ρ := h
        simp only [Matrix.diagonal, Matrix.of_apply, eq_self_iff_true, if_true]
        rw [if_pos h', one_mul, if_pos h]
        exact hcoord_sq y
      · have h' : ¬ (boolProblem θ (gOf θ)).correct ((boolProblem θ (gOf θ)).typ y) ρ := h
        simp [Matrix.diagonal, Matrix.of_apply, h', h]
    · intro b _ hb
      simp [Matrix.diagonal, Matrix.of_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ y) h
  have hT : ‖w‖ ^ 2 = ∑ y, (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) := by
    rw [hnorm_sq]
    exact Finset.sum_congr rfl (fun y _ => hcoord_sq y)
  -- the two halves of the mass are equal
  have hpos_part : ∑ y, (if 0 ≤ θ y then |θ y| * ‖φ y‖ ^ 2 else 0) =
      ∑ y, (if 0 ≤ θ y then 0 else |θ y| * ‖φ y‖ ^ 2) := by
    have h1 : ∑ y, θ y * ‖φ y‖ ^ 2 = ∑ y, (if 0 ≤ θ y then |θ y| * ‖φ y‖ ^ 2 else 0) -
        ∑ y, (if 0 ≤ θ y then 0 else |θ y| * ‖φ y‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs with h
      · rw [abs_of_nonneg h]
        ring
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    linarith
  have hhalf : ‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ ^ 2 = ‖w‖ ^ 2 / 2 := by
    rw [hM, hT]
    have hsplit : ∑ y, (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) =
        (2 : ℝ) ^ n * (∑ y, (if 0 ≤ θ y then |θ y| * ‖φ y‖ ^ 2 else 0) +
          ∑ y, (if 0 ≤ θ y then 0 else |θ y| * ‖φ y‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    rw [hsplit]
    have hρ : ρ = 0 ∨ ρ = 1 := by
      have : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      exact this ρ
    rcases hρ with rfl | rfl
    · have : ∀ y, ((if (0 : ZMod 2) = gOf θ y then (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) else 0) =
          (2 : ℝ) ^ n * (if 0 ≤ θ y then 0 else |θ y| * ‖φ y‖ ^ 2)) := by
        intro y
        by_cases hy : 0 ≤ θ y
        · simp [gOf, hy]
        · simp [gOf, hy]
      rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, hpos_part]
      ring
    · have : ∀ y, ((if (1 : ZMod 2) = gOf θ y then (2 : ℝ) ^ n * (|θ y| * ‖φ y‖ ^ 2) else 0) =
          (2 : ℝ) ^ n * (if 0 ≤ θ y then |θ y| * ‖φ y‖ ^ 2 else 0)) := by
        intro y
        by_cases hy : 0 ≤ θ y
        · simp [gOf, hy]
        · simp [gOf, hy]
      rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, hpos_part]
      ring
  -- conclude
  have h0 : 0 ≤ ‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ := norm_nonneg _
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs2pos]
  have hsq : (‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ * Real.sqrt 2) ^ 2 = ‖w‖ ^ 2 := by
    rw [mul_pow, hhalf, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have : ‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ * Real.sqrt 2 = ‖w‖ := by
    have h1 : 0 ≤ ‖app ((boolProblem θ (gOf θ)).Mrho ρ) w‖ * Real.sqrt 2 := by positivity
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
    rwa [abs_of_nonneg h1, abs_of_nonneg (norm_nonneg _)] at this
  rw [this]
