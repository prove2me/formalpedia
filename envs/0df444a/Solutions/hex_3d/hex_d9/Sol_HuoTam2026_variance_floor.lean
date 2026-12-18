-- Prove2me | solution 1 for HuoTam2026.variance_floor
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:39:20.860392+00:00
-- url     : https://prove2.me/submissions/de0dc7a2-539c-4b7a-9d61-c290bf123d0d

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

open Matrix
open scoped ComplexOrder
open HuoTam2026

private lemma variance_eq_sum {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    variance w Z = ∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z)) := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by
    have : (∑ i, (w i : ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, h.sum_one, Complex.ofReal_one]
  have hWadj : (wMean w Z)ᴴ = ∑ i, (w i : ℂ) • (Z i)ᴴ := by
    simp only [wMean, conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have h1 : (∑ i, (w i : ℂ) • ((Z i - wMean w Z)ᴴ * (Z i - wMean w Z))) =
      ∑ i, ((w i : ℂ) • ((Z i)ᴴ * Z i) - (w i : ℂ) • ((Z i)ᴴ * wMean w Z) -
        (w i : ℂ) • ((wMean w Z)ᴴ * Z i) + (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, smul_sub, smul_sub, smul_sub]
    abel
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have t1 : (∑ i, (w i : ℂ) • ((Z i)ᴴ * Z i)) = wSecond w Z := rfl
  have t2 : (∑ i, (w i : ℂ) • ((Z i)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [hWadj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
  have t3 : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * wMean w Z := by
    have : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * Z i)) = (wMean w Z)ᴴ * ∑ i, (w i : ℂ) • Z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm]
    rw [this]; rfl
  have t4 : (∑ i, (w i : ℂ) • ((wMean w Z)ᴴ * wMean w Z)) = (wMean w Z)ᴴ * wMean w Z := by
    rw [← Finset.sum_smul, hsumC, one_smul]
  rw [t1, t2, t3, t4, variance]
  abel

private lemma one_sub_wSecond_eq {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    1 - wSecond w Z = ∑ i, (w i : ℂ) • (1 - (Z i)ᴴ * Z i) := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by
    have : (∑ i, (w i : ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, h.sum_one, Complex.ofReal_one]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
  rfl

private lemma frobSq_eq_sum_normSq {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    frobSq A = ∑ k, ∑ j, Complex.normSq (A k j) := by
  rw [Finset.sum_comm]
  simp only [frobSq, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp

private lemma frobSq_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    0 ≤ frobSq A := by
  rw [frobSq_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma frobSq_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    frobSq A = 0 ↔ A = 0 := by
  rw [frobSq_eq_sum_normSq]
  constructor
  · intro h0
    ext j i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (A j i)).mp h0 j (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Complex.normSq_nonneg (A j i)).mp h1 i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp h2
  · intro h0; subst h0; simp

private lemma frobSq_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U V : unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    frobSq (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)) = frobSq A := by
  dsimp [frobSq]
  have h1 : (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ))ᴴ *
      (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)) =
      star (V : Matrix n n ℂ) * Aᴴ * (U : Matrix n n ℂ) *
      (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)) := by
    simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose, mul_assoc]
  rw [h1]
  have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  have hV : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
  have h2 : star (V : Matrix n n ℂ) * Aᴴ * (U : Matrix n n ℂ) *
      (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ)) =
      star (V : Matrix n n ℂ) * (Aᴴ * A) * (V : Matrix n n ℂ) := by
    calc star (V : Matrix n n ℂ) * Aᴴ * (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * A * (V : Matrix n n ℂ))
        = star (V : Matrix n n ℂ) * Aᴴ * ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) * A * (V : Matrix n n ℂ) := by
            simp only [mul_assoc]
      _ = star (V : Matrix n n ℂ) * Aᴴ * 1 * A * (V : Matrix n n ℂ) := by rw [hU]
      _ = star (V : Matrix n n ℂ) * (Aᴴ * A) * (V : Matrix n n ℂ) := by simp only [mul_one, mul_assoc]
  rw [h2, trace_mul_cycle, hV, one_mul]

private lemma sum_frobSq_eq_trace_variance {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    ∑ i, w i * frobSq (Z i - wMean w Z) = (trace (variance w Z)).re := by
  rw [variance_eq_sum w Z h, trace_sum]
  simp only [trace_smul, Complex.re_sum, smul_eq_mul, frobSq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma unitary_conj_det {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    det ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) = det M := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul]
  have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  rw [hU, det_one, one_mul]

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
  calc ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * X * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          Y * star (U : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = (U : Matrix n n ℂ) * X * 1 * Y * star (U : Matrix n n ℂ) := by
        rw [Unitary.coe_star_mul_self]
    _ = (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
        simp only [mul_one, mul_assoc]

private lemma eigenvalues_bounds_of_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} {a ρ : ℝ} (ha : 0 ≤ a)
    (h1 : (X - (a : ℂ) • 1).PosSemidef) (h2 : ((ρ : ℂ) • 1 - X).PosSemidef) :
    ∃ (hX : X.IsHermitian), X.PosSemidef ∧ ∀ k, a ≤ hX.eigenvalues k ∧ hX.eigenvalues k ≤ ρ := by
  have ha1 : ((a : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
    have : ((a : ℂ) • (1 : Matrix n n ℂ)) = (a : ℝ) • (1 : Matrix n n ℂ) := by simp
    rw [this]
    exact Matrix.PosSemidef.one.smul ha
  have hX_psd : X.PosSemidef := by
    have : X = (X - (a : ℂ) • 1) + (a : ℂ) • 1 := by abel
    rw [this]
    exact h1.add ha1
  let hX := hX_psd.isHermitian
  refine ⟨hX, hX_psd, fun k => ?_⟩
  let U := hX.eigenvectorUnitary
  have hconj : Unitary.conjStarAlgAut ℂ _ (star U) X =
      diagonal (fun k => (hX.eigenvalues k : ℂ)) := by
    simpa [U, Function.comp_def] using hX.conjStarAlgAut_star_eigenvectorUnitary
  have hdiag1 : (diagonal (fun k => ((hX.eigenvalues k - a : ℝ) : ℂ))).PosSemidef := by
    have heq : diagonal (fun k => ((hX.eigenvalues k - a : ℝ) : ℂ)) =
        (U : Matrix n n ℂ)ᴴ * (X - (a : ℂ) • 1) * (U : Matrix n n ℂ) := by
      have hsub : diagonal (fun k => ((hX.eigenvalues k - a : ℝ) : ℂ)) =
          Unitary.conjStarAlgAut ℂ _ (star U) (X - (a : ℂ) • 1) := by
        rw [map_sub, map_smul, map_one, hconj]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsub, Unitary.conjStarAlgAut_star_apply]
      simp [star_eq_conjTranspose, mul_assoc]
    rw [heq]
    exact h1.conjTranspose_mul_mul_same _
  have hdiag2 : (diagonal (fun k => ((ρ - hX.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
    have heq : diagonal (fun k => ((ρ - hX.eigenvalues k : ℝ) : ℂ)) =
        (U : Matrix n n ℂ)ᴴ * ((ρ : ℂ) • 1 - X) * (U : Matrix n n ℂ) := by
      have hsub : diagonal (fun k => ((ρ - hX.eigenvalues k : ℝ) : ℂ)) =
          Unitary.conjStarAlgAut ℂ _ (star U) ((ρ : ℂ) • 1 - X) := by
        rw [map_sub, map_smul, map_one, hconj]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hsub, Unitary.conjStarAlgAut_star_apply]
      simp [star_eq_conjTranspose, mul_assoc]
    rw [heq]
    exact h2.conjTranspose_mul_mul_same _
  have hle1 : 0 ≤ ((hX.eigenvalues k - a : ℝ) : ℂ) := posSemidef_diagonal_iff.mp hdiag1 k
  have hle2 : 0 ≤ ((ρ - hX.eigenvalues k : ℝ) : ℂ) := posSemidef_diagonal_iff.mp hdiag2 k
  rw [Complex.zero_le_real] at hle1 hle2
  exact ⟨by linarith, by linarith⟩

private lemma phi_eq_sum_harnackF_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX_psd : X.PosSemidef) :
    Phi X = ∑ k, harnackF (hX_psd.isHermitian.eigenvalues k) := by
  let hX := hX_psd.isHermitian
  let U := hX.eigenvectorUnitary
  let lam := hX.eigenvalues
  have hlam_nn : ∀ k, 0 ≤ lam k := hX_psd.eigenvalues_nonneg
  have hX_spec : X = (U : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
  have hX2 : Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hX.eq]
    rw [hX_spec, unitary_conj_mul, diagonal_mul_diagonal]
    congr 2; ext k; push_cast; ring
  have hcp : (Xᴴ * X).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((lam k ^ 2 : ℝ) : ℂ)) := by
    rw [hX2, charpoly_mul_comm, ← mul_assoc]
    have hU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    rw [hU, one_mul, charpoly_diagonal]
  have hroots : (Xᴴ * X).charpoly.roots =
      Multiset.map (fun k => ((lam k ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots2 := (isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues
  have heq_ms : Multiset.map (fun k => ((lam k ^ 2 : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (RCLike.ofReal ∘ (isHermitian_conjTranspose_mul_self X).eigenvalues) Finset.univ.val :=
    hroots.symm.trans hroots2
  have hsum := congrArg (fun ms : Multiset ℂ => (ms.map (fun z => harnackF (Real.sqrt z.re))).sum) heq_ms
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hsum
  change (∑ k, harnackF (Real.sqrt (lam k ^ 2))) = ∑ k, harnackF (singVal X k) at hsum
  rw [Phi, ← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.sqrt_sq (hlam_nn k)]

private lemma harnackF_quadratic_lower {a ρ x y : ℝ}
    (ha : 0 ≤ a) (hρ : ρ < 1) (hx : x ∈ Set.Icc a ρ) (hy : y ∈ Set.Icc a ρ) :
    2 * a / (1 - a ^ 2) ^ 2 * (y - x) ^ 2 ≤ harnackF y - harnackF x - 2 / (1 - x ^ 2) * (y - x) := by
  set c : ℝ := 2 * a / (1 - a ^ 2) ^ 2
  let g : ℝ → ℝ := fun t => harnackF t - harnackF x - 2 / (1 - x ^ 2) * (t - x) - c * (t - x) ^ 2
  let g' : ℝ → ℝ := fun t => 2 / (1 - t ^ 2) - 2 / (1 - x ^ 2) - 2 * c * (t - x)
  have hderiv : ∀ t ∈ Set.Icc a ρ, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans ha ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hρ
    have hp : 0 < 1 + t := by linarith
    have hm : 0 < 1 - t := by linarith
    have ht2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hp.ne'
    have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log hm.ne'
      simpa [div_eq_mul_inv] using this
    have hdF : HasDerivAt harnackF (2 / (1 - t ^ 2)) t := by
      have heq : ∀ᶠ s in nhds t, harnackF s = Real.log (1 + s) - Real.log (1 - s) := by
        filter_upwards [IsOpen.mem_nhds (isOpen_Ioo (a := -1) (b := 1)) ⟨by linarith, ht1⟩] with s hs
        rw [harnackF, Real.log_div (by linarith [hs.1]) (by linarith [hs.2])]
      have hsub := hd1.sub hd2
      have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
        field_simp [hp.ne', hm.ne', ht2]
        ring
      rw [hval] at hsub
      exact hsub.congr_of_eventuallyEq heq
    have hdl : HasDerivAt (fun s => 2 / (1 - x ^ 2) * (s - x)) (2 / (1 - x ^ 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (2 / (1 - x ^ 2))
    have hdq : HasDerivAt (fun s => c * (s - x) ^ 2) (2 * c * (t - x)) t := by
      have := (((hasDerivAt_id t).sub_const x).pow 2).const_mul c
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    exact ((hdF.sub_const (harnackF x)).sub hdl).sub hdq
  have hg'_factor : ∀ t ∈ Set.Icc a ρ,
      g' t = 2 * (t - x) * ((t + x) / ((1 - t ^ 2) * (1 - x ^ 2)) - c) := by
    intro t ht
    have ht1 : 1 - t ^ 2 ≠ 0 := by nlinarith [le_trans ha ht.1, lt_of_le_of_lt ht.2 hρ]
    have hx1 : 1 - x ^ 2 ≠ 0 := by nlinarith [le_trans ha hx.1, lt_of_le_of_lt hx.2 hρ]
    dsimp [g']
    field_simp [ht1, hx1]
    ring
  have hge_c : ∀ t ∈ Set.Icc a ρ, c ≤ (t + x) / ((1 - t ^ 2) * (1 - x ^ 2)) := by
    intro t ht
    have ha1 : 0 < 1 - a ^ 2 := by nlinarith [ha, lt_of_le_of_lt (le_trans hx.1 hx.2) hρ]
    have ht1 : 0 < 1 - t ^ 2 := by nlinarith [le_trans ha ht.1, lt_of_le_of_lt ht.2 hρ]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [le_trans ha hx.1, lt_of_le_of_lt hx.2 hρ]
    have hle_t : 1 - t ^ 2 ≤ 1 - a ^ 2 := by nlinarith [ha, ht.1]
    have hle_x : 1 - x ^ 2 ≤ 1 - a ^ 2 := by nlinarith [ha, hx.1]
    have hden : (1 - t ^ 2) * (1 - x ^ 2) ≤ (1 - a ^ 2) ^ 2 := by nlinarith
    have hnum : 2 * a ≤ t + x := by linarith [ht.1, hx.1]
    dsimp [c]
    rw [div_le_div_iff₀ (pow_pos ha1 2) (mul_pos ht1 hx1)]
    exact mul_le_mul hnum hden (mul_pos ht1 hx1).le (by linarith [ha, ht.1, hx.1])
  have hg_zero : g x = 0 := by simp [g]
  have hg_nn : 0 ≤ g y := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hcont : ContinuousOn g (Set.Icc x y) := fun t ht =>
        (hderiv t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩).continuousAt.continuousWithinAt
      have hd_open : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t := fun t ht =>
        hderiv t ⟨le_trans hx.1 ht.1.le, le_trans ht.2.le hy.2⟩
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxy hcont hd_open
      have ht_icc : t ∈ Set.Icc a ρ := ⟨le_trans hx.1 ht.1.le, le_trans ht.2.le hy.2⟩
      have hg'_nn : 0 ≤ g' t := by
        rw [hg'_factor t ht_icc]
        have h1 : 0 ≤ t - x := by linarith [ht.1]
        have h2 : 0 ≤ (t + x) / ((1 - t ^ 2) * (1 - x ^ 2)) - c := sub_nonneg.mpr (hge_c t ht_icc)
        positivity
      rw [hg_zero, sub_zero] at hslope
      have : g y = g' t * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
      rw [this]
      exact mul_nonneg hg'_nn (sub_nonneg.mpr hxy.le)
    · simp [g]
    · have hcont : ContinuousOn g (Set.Icc y x) := fun t ht =>
        (hderiv t ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt
      have hd_open : ∀ t ∈ Set.Ioo y x, HasDerivAt g (g' t) t := fun t ht =>
        hderiv t ⟨le_trans hy.1 ht.1.le, le_trans ht.2.le hx.2⟩
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g g' hyx hcont hd_open
      have ht_icc : t ∈ Set.Icc a ρ := ⟨le_trans hy.1 ht.1.le, le_trans ht.2.le hx.2⟩
      have hg'_np : g' t ≤ 0 := by
        rw [hg'_factor t ht_icc]
        have h1 : t - x ≤ 0 := by linarith [ht.2]
        have h2 : 0 ≤ (t + x) / ((1 - t ^ 2) * (1 - x ^ 2)) - c := sub_nonneg.mpr (hge_c t ht_icc)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1) h2
      rw [hg_zero, zero_sub] at hslope
      have : g y = (-g' t) * (x - y) := by
        have h1 : -g y = g' t * (x - y) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
        linarith
      rw [this]
      exact mul_nonneg (neg_nonneg.mpr hg'_np) (sub_nonneg.mpr hyx.le)
  dsimp [g] at hg_nn
  linarith

private lemma unitary_normSq_row_sum {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (hC : C * star C = 1) (k : n) :
    ∑ j, Complex.normSq (C k j) = 1 := by
  have hkk := congrArg (fun M : Matrix n n ℂ => (M k k).re) hC
  simp only [mul_apply, star_apply, one_apply_eq, Complex.one_re, Complex.re_sum] at hkk
  rw [← hkk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma unitary_normSq_col_sum {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℂ) (hC : star C * C = 1) (j : n) :
    ∑ k, Complex.normSq (C k j) = 1 := by
  have hjj := congrArg (fun M : Matrix n n ℂ => (M j j).re) hC
  simp only [mul_apply, star_apply, one_apply_eq, Complex.one_re, Complex.re_sum] at hjj
  rw [← hjj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) (a ρ : ℝ)
    (ha : 0 ≤ a) (haρ : a < ρ) (hρ : ρ < 1)
    (hZ : ∀ i, (Z i - (a : ℂ) • 1).PosSemidef ∧ ((ρ : ℂ) • 1 - Z i).PosSemidef) :
    detGap w Z + 2 * a / (1 - a ^ 2) ^ 2 * (trace (variance w Z)).re ≤ logGap w Z ∧
      (1 / (1 - a ^ 2) + 2 * a / (1 - a ^ 2) ^ 2) * ∑ i, w i * frobSq (Z i - wMean w Z) ≤
        detGap w Z + 2 * a / (1 - a ^ 2) ^ 2 * (trace (variance w Z)).re ∧
      ((1 / (1 - a ^ 2) + 2 * a / (1 - a ^ 2) ^ 2) * ∑ i, w i * frobSq (Z i - wMean w Z) =
          logGap w Z ↔ ∀ i j, Z i = Z j) := by
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hs := h.sum_one
    rw [hne, Finset.sum_empty] at hs
    norm_num at hs
  have ha_sq_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by
    have : (∑ i, (w i : ℂ)) = ((∑ i, w i : ℝ) : ℂ) := by push_cast; rfl
    rw [this, h.sum_one, Complex.ofReal_one]
  set W : Matrix n n ℂ := wMean w Z
  set S : Matrix n n ℂ := wSecond w Z
  set V : Matrix n n ℂ := variance w Z
  have hW_sub_a : (W - (a : ℂ) • 1).PosSemidef := by
    have heq : W - (a : ℂ) • 1 = ∑ i, (w i : ℝ) • (Z i - (a : ℂ) • 1) := by
      have hreal : ∀ i, (w i : ℝ) • (Z i - (a : ℂ) • 1) = (w i : ℂ) • (Z i - (a : ℂ) • 1) :=
        fun i => by ext r c; simp
      simp_rw [hreal]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
      rfl
    rw [heq]
    exact Matrix.posSemidef_sum _ fun i _ => (hZ i).1.smul (h.pos i).le
  have hrho_sub_W : ((ρ : ℂ) • 1 - W).PosSemidef := by
    have heq : (ρ : ℂ) • 1 - W = ∑ i, (w i : ℝ) • ((ρ : ℂ) • 1 - Z i) := by
      have hreal : ∀ i, (w i : ℝ) • ((ρ : ℂ) • 1 - Z i) = (w i : ℂ) • ((ρ : ℂ) • 1 - Z i) :=
        fun i => by ext r c; simp
      simp_rw [hreal]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
      rfl
    rw [heq]
    exact Matrix.posSemidef_sum _ fun i _ => (hZ i).2.smul (h.pos i).le
  obtain ⟨hW_herm, hW_psd, hW_eigs⟩ := eigenvalues_bounds_of_Icc ha hW_sub_a hrho_sub_W
  have hZi_info : ∀ i, ∃ (hZi : (Z i).IsHermitian), (Z i).PosSemidef ∧
      ∀ k, a ≤ hZi.eigenvalues k ∧ hZi.eigenvalues k ≤ ρ :=
    fun i => eigenvalues_bounds_of_Icc ha (hZ i).1 (hZ i).2
  let Uw := hW_herm.eigenvectorUnitary
  let μ := hW_herm.eigenvalues
  have hW_spec : W = (Uw : Matrix n n ℂ) * diagonal (fun k => (μ k : ℂ)) * star (Uw : Matrix n n ℂ) := by
    simpa [Uw, Unitary.conjStarAlgAut_apply, Function.comp_def] using hW_herm.spectral_theorem
  -- Step 1: Jensen strong convexity: (2a/(1-a^2)^2) tr V <= avgPhi - Phi W
  have h_jensen_sc : 2 * a / (1 - a ^ 2) ^ 2 * (trace V).re ≤ avgPhi w Z - Phi W := by
    have h_per_i : ∀ i, 2 * a / (1 - a ^ 2) ^ 2 * frobSq (Z i - W) ≤
        Phi (Z i) - Phi W - ∑ k, (2 / (1 - μ k ^ 2)) *
          ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re := by
      intro i
      obtain ⟨hZi, hZi_psd, hZi_eigs⟩ := hZi_info i
      let Ui := hZi.eigenvectorUnitary
      let lam := hZi.eigenvalues
      let C : Matrix n n ℂ := star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)
      have hUi_ms : (Ui : Matrix n n ℂ) * star (Ui : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self Ui
      have hUw_ms : (Uw : Matrix n n ℂ) * star (Uw : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self Uw
      have hUi_sm : star (Ui : Matrix n n ℂ) * (Ui : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self Ui
      have hUw_sm : star (Uw : Matrix n n ℂ) * (Uw : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self Uw
      have hC_row : C * star C = 1 := by
        calc (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) *
              star (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ))
            = star (Uw : Matrix n n ℂ) * ((Ui : Matrix n n ℂ) * star (Ui : Matrix n n ℂ)) *
                (Uw : Matrix n n ℂ) := by simp only [star_mul, star_star, mul_assoc]
          _ = star (Uw : Matrix n n ℂ) * 1 * (Uw : Matrix n n ℂ) := by rw [hUi_ms]
          _ = 1 := by rw [mul_one, hUw_sm]
      have hC_col : star C * C = 1 := by
        calc star (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) *
              (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ))
            = star (Ui : Matrix n n ℂ) * ((Uw : Matrix n n ℂ) * star (Uw : Matrix n n ℂ)) *
                (Ui : Matrix n n ℂ) := by simp only [star_mul, star_star, mul_assoc]
          _ = star (Ui : Matrix n n ℂ) * 1 * (Ui : Matrix n n ℂ) := by rw [hUw_ms]
          _ = 1 := by rw [mul_one, hUi_sm]
      have h_term : ∀ k j, Complex.normSq (C k j) * (2 * a / (1 - a ^ 2) ^ 2 * (lam j - μ k) ^ 2) ≤
          Complex.normSq (C k j) * (harnackF (lam j) - harnackF (μ k) -
            2 / (1 - μ k ^ 2) * (lam j - μ k)) := by
        intro k j
        exact mul_le_mul_of_nonneg_left
          (harnackF_quadratic_lower ha hρ (hW_eigs k) (hZi_eigs j)) (Complex.normSq_nonneg _)
      have h_sum_kj := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_term k j
      have hZ_spec : Z i = (Ui : Matrix n n ℂ) * diagonal (fun j => (lam j : ℂ)) * star (Ui : Matrix n n ℂ) := by
        simpa [Ui, Unitary.conjStarAlgAut_apply, Function.comp_def] using hZi.spectral_theorem
      have h_frob : ∑ k, ∑ j, Complex.normSq (C k j) * (lam j - μ k) ^ 2 = frobSq (Z i - W) := by
        rw [← frobSq_unitary_conj Uw Ui (Z i - W), frobSq_eq_sum_normSq]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        have h_entry : (star (Uw : Matrix n n ℂ) * (Z i - W) * (Ui : Matrix n n ℂ)) k j =
            C k j * ((lam j - μ k : ℝ) : ℂ) := by
          have h1 : star (Uw : Matrix n n ℂ) * Z i * (Ui : Matrix n n ℂ) =
              C * diagonal (fun r => (lam r : ℂ)) := by
            rw [hZ_spec]
            calc star (Uw : Matrix n n ℂ) * ((Ui : Matrix n n ℂ) * diagonal (fun r => (lam r : ℂ)) *
                    star (Ui : Matrix n n ℂ)) * (Ui : Matrix n n ℂ)
                = (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) * diagonal (fun r => (lam r : ℂ)) *
                    (star (Ui : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) := by simp only [mul_assoc]
              _ = C * diagonal (fun r => (lam r : ℂ)) := by rw [hUi_sm, mul_one]
          have h2 : star (Uw : Matrix n n ℂ) * W * (Ui : Matrix n n ℂ) =
              diagonal (fun r => (μ r : ℂ)) * C := by
            rw [hW_spec]
            calc star (Uw : Matrix n n ℂ) * ((Uw : Matrix n n ℂ) * diagonal (fun r => (μ r : ℂ)) *
                    star (Uw : Matrix n n ℂ)) * (Ui : Matrix n n ℂ)
                = (star (Uw : Matrix n n ℂ) * (Uw : Matrix n n ℂ)) * diagonal (fun r => (μ r : ℂ)) *
                    (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) := by simp only [mul_assoc]
              _ = diagonal (fun r => (μ r : ℂ)) * C := by rw [hUw_sm, one_mul]
          rw [mul_sub, sub_mul, h1, h2, Matrix.sub_apply, mul_diagonal, diagonal_mul]
          push_cast; ring
        rw [h_entry, Complex.normSq_mul, Complex.normSq_ofReal]
        ring
      have h_phiZ : ∑ k, ∑ j, Complex.normSq (C k j) * harnackF (lam j) = Phi (Z i) := by
        rw [phi_eq_sum_harnackF_eigenvalues hZi_psd, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, unitary_normSq_col_sum C hC_col j, one_mul]
      have h_phiW : ∑ k, ∑ j, Complex.normSq (C k j) * harnackF (μ k) = Phi W := by
        rw [phi_eq_sum_harnackF_eigenvalues hW_psd]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, unitary_normSq_row_sum C hC_row k, one_mul]
      have h_lin : ∑ k, ∑ j, Complex.normSq (C k j) * (2 / (1 - μ k ^ 2) * (lam j - μ k)) =
          ∑ k, (2 / (1 - μ k ^ 2)) *
            ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h_entry : ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re =
            ∑ j, Complex.normSq (C k j) * (lam j - μ k) := by
          have h1 : star (Uw : Matrix n n ℂ) * Z i * (Uw : Matrix n n ℂ) =
              C * diagonal (fun r => (lam r : ℂ)) * star C := by
            rw [hZ_spec]
            calc star (Uw : Matrix n n ℂ) * ((Ui : Matrix n n ℂ) * diagonal (fun r => (lam r : ℂ)) *
                    star (Ui : Matrix n n ℂ)) * (Uw : Matrix n n ℂ)
                = (star (Uw : Matrix n n ℂ) * (Ui : Matrix n n ℂ)) * diagonal (fun r => (lam r : ℂ)) *
                    (star (Ui : Matrix n n ℂ) * (Uw : Matrix n n ℂ)) := by simp only [mul_assoc]
              _ = C * diagonal (fun r => (lam r : ℂ)) * star C := by simp [C, star_mul]
          have h2 : star (Uw : Matrix n n ℂ) * W * (Uw : Matrix n n ℂ) =
              diagonal (fun r => (μ r : ℂ)) := by
            rw [hW_spec]
            calc star (Uw : Matrix n n ℂ) * ((Uw : Matrix n n ℂ) * diagonal (fun r => (μ r : ℂ)) *
                    star (Uw : Matrix n n ℂ)) * (Uw : Matrix n n ℂ)
                = (star (Uw : Matrix n n ℂ) * (Uw : Matrix n n ℂ)) * diagonal (fun r => (μ r : ℂ)) *
                    (star (Uw : Matrix n n ℂ) * (Uw : Matrix n n ℂ)) := by simp only [mul_assoc]
              _ = diagonal (fun r => (μ r : ℂ)) := by rw [hUw_sm, one_mul, mul_one]
          rw [mul_sub, sub_mul, h1, h2, Matrix.sub_apply, Complex.sub_re, diagonal_apply_eq]
          have h1_re : ((C * diagonal (fun r => (lam r : ℂ)) * star C) k k).re =
              ∑ j, Complex.normSq (C k j) * lam j := by
            rw [Matrix.mul_assoc, mul_apply]
            simp_rw [diagonal_mul]
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_left_comm, star_apply, Complex.star_def, Complex.mul_conj]
            simp [mul_comm]
          have h2_re : (μ k : ℂ).re = ∑ j, Complex.normSq (C k j) * μ k := by
            rw [← Finset.sum_mul, unitary_normSq_row_sum C hC_row k, one_mul, Complex.ofReal_re]
          rw [h1_re, h2_re, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h_entry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hL : ∑ k, ∑ j, Complex.normSq (C k j) * (2 * a / (1 - a ^ 2) ^ 2 * (lam j - μ k) ^ 2) =
          2 * a / (1 - a ^ 2) ^ 2 * frobSq (Z i - W) := by
        rw [← h_frob, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR : ∑ k, ∑ j, Complex.normSq (C k j) * (harnackF (lam j) - harnackF (μ k) -
            2 / (1 - μ k ^ 2) * (lam j - μ k)) =
          Phi (Z i) - Phi W - ∑ k, (2 / (1 - μ k ^ 2)) *
            ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re := by
        have hsplit : ∀ k j, Complex.normSq (C k j) * (harnackF (lam j) - harnackF (μ k) -
            2 / (1 - μ k ^ 2) * (lam j - μ k)) =
            Complex.normSq (C k j) * harnackF (lam j) -
            Complex.normSq (C k j) * harnackF (μ k) -
            Complex.normSq (C k j) * (2 / (1 - μ k ^ 2) * (lam j - μ k)) := fun k j => by ring
        simp only [hsplit, Finset.sum_sub_distrib, h_phiZ, h_phiW, h_lin]
      linarith [h_sum_kj, hL, hR]
    have h_sum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h_per_i i) (h.pos i).le
    have hL_sum : ∑ i, w i * (2 * a / (1 - a ^ 2) ^ 2 * frobSq (Z i - W)) =
        2 * a / (1 - a ^ 2) ^ 2 * (trace V).re := by
      rw [← sum_frobSq_eq_trace_variance w Z h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h_lin_zero : ∑ i, w i * ∑ k, (2 / (1 - μ k ^ 2)) *
        ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re = 0 := by
      have h1 : ∀ i, w i * ∑ k, (2 / (1 - μ k ^ 2)) *
          ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re =
          ∑ k, (2 / (1 - μ k ^ 2)) *
            (w i * ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re) := by
        intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum]
      have h_inner : ∑ i, w i * ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re = 0 := by
        have h_sum_Z : ∑ i, (w i : ℂ) • (Z i - W) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsumC, one_smul]
          change W - W = 0
          exact sub_self W
        have h_mat : (∑ i, (w i : ℂ) • (star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ))) = 0 := by
          have : (∑ i, (w i : ℂ) • (star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ))) =
              star (Uw : Matrix n n ℂ) * (∑ i, (w i : ℂ) • (Z i - W)) * (Uw : Matrix n n ℂ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc (w i : ℂ) • (star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ))
                = ((w i : ℂ) • (star (Uw : Matrix n n ℂ) * (Z i - W))) * (Uw : Matrix n n ℂ) :=
                    (smul_mul_assoc _ _ _).symm
              _ = (star (Uw : Matrix n n ℂ) * ((w i : ℂ) • (Z i - W))) * (Uw : Matrix n n ℂ) := by
                    rw [mul_smul_comm]
          rw [this, h_sum_Z, mul_zero, zero_mul]
        have hkk := congrArg (fun M : Matrix n n ℂ => (M k k).re) h_mat
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Complex.zero_re,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hkk
        exact hkk
      rw [h_inner, mul_zero]
    have hR_sum : ∑ i, w i * (Phi (Z i) - Phi W - ∑ k, (2 / (1 - μ k ^ 2)) *
        ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re) =
        avgPhi w Z - Phi W := by
      have hsplit : ∀ i, w i * (Phi (Z i) - Phi W - ∑ k, (2 / (1 - μ k ^ 2)) *
          ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re) =
          w i * Phi (Z i) - w i * Phi W - w i * ∑ k, (2 / (1 - μ k ^ 2)) *
          ((star (Uw : Matrix n n ℂ) * (Z i - W) * (Uw : Matrix n n ℂ)) k k).re := fun i => by ring
      simp only [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_one, one_mul, h_lin_zero, sub_zero]
      rfl
    linarith [h_sum_i, hL_sum, hR_sum]
  -- Step 2: Determinant & log identities
  have hV_psd : V.PosSemidef := by
    dsimp [V]
    rw [variance_eq_sum w Z h]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    have hi : ((w i : ℂ) • ((Z i - W)ᴴ * (Z i - W))) = (w i : ℝ) • ((Z i - W)ᴴ * (Z i - W)) := by simp
    rw [hi]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (h.pos i).le
  have hA_pd : (1 - S).PosDef := by
    dsimp [S]
    rw [one_sub_wSecond_eq w Z h]
    refine Matrix.posDef_sum hm_ne fun i _ => ?_
    have hi : ((w i : ℂ) • (1 - (Z i)ᴴ * Z i)) = (w i : ℝ) • (1 - (Z i)ᴴ * Z i) := by simp
    rw [hi]
    exact (h.contr i).smul (h.pos i)
  set A : Matrix n n ℂ := 1 - S
  set B : Matrix n n ℂ := 1 - Wᴴ * W
  have hB_eq : B = A + V := by dsimp [A, B, V, variance]; abel
  have hB_pd : B.PosDef := hB_eq ▸ hA_pd.add_posSemidef hV_psd
  have hB_spec : B = (Uw : Matrix n n ℂ) * diagonal (fun k => ((1 - μ k ^ 2 : ℝ) : ℂ)) * star (Uw : Matrix n n ℂ) := by
    have hW2 : Wᴴ * W = (Uw : Matrix n n ℂ) * diagonal (fun k => ((μ k ^ 2 : ℝ) : ℂ)) * star (Uw : Matrix n n ℂ) := by
      conv_lhs => lhs; rw [hW_herm.eq]
      rw [hW_spec, unitary_conj_mul, diagonal_mul_diagonal]
      congr 2; ext k; push_cast; ring
    have h1_eq : (1 : Matrix n n ℂ) = (Uw : Matrix n n ℂ) * 1 * star (Uw : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self Uw).symm
    dsimp [B]
    conv_lhs => rw [h1_eq, hW2]
    rw [← sub_mul, ← mul_sub]
    congr 2
    rw [← diagonal_one, diagonal_sub]
    congr 1; ext k; push_cast; ring
  have hμ_sq_lt : ∀ k, 0 < 1 - μ k ^ 2 := by
    intro k
    have hk := hW_eigs k
    nlinarith [le_trans ha hk.1, lt_of_le_of_lt hk.2 hρ]
  let d : n → ℝ := fun k => (Real.sqrt (1 - μ k ^ 2))⁻¹
  let dinv : n → ℝ := fun k => Real.sqrt (1 - μ k ^ 2)
  let D : Matrix n n ℂ := diagonal (fun k => (d k : ℂ))
  let Dinv : Matrix n n ℂ := diagonal (fun k => (dinv k : ℂ))
  set R : Matrix n n ℂ := (Uw : Matrix n n ℂ) * D * star (Uw : Matrix n n ℂ)
  set Rinv : Matrix n n ℂ := (Uw : Matrix n n ℂ) * Dinv * star (Uw : Matrix n n ℂ)
  have hR_adj : Rᴴ = R := by
    dsimp [R]
    change star ((Uw : Matrix n n ℂ) * D * star (Uw : Matrix n n ℂ)) = _
    rw [star_mul, star_mul, star_star, mul_assoc]
    have hD_adj : star D = D := by
      ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
    rw [hD_adj]
  have hRBR : R * B * R = 1 := by
    rw [hB_spec]
    dsimp [R]
    rw [unitary_conj_mul, unitary_conj_mul]
    have hdiag : D * diagonal (fun k => ((1 - μ k ^ 2 : ℝ) : ℂ)) * D = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext i
      have hpos := hμ_sq_lt i
      have hsq : Real.sqrt (1 - μ i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      calc (Real.sqrt (1 - μ i ^ 2))⁻¹ * (1 - μ i ^ 2) * (Real.sqrt (1 - μ i ^ 2))⁻¹
          = (Real.sqrt (1 - μ i ^ 2))⁻¹ * (Real.sqrt (1 - μ i ^ 2) * Real.sqrt (1 - μ i ^ 2)) *
              (Real.sqrt (1 - μ i ^ 2))⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
        _ = ((Real.sqrt (1 - μ i ^ 2))⁻¹ * Real.sqrt (1 - μ i ^ 2)) *
              (Real.sqrt (1 - μ i ^ 2) * (Real.sqrt (1 - μ i ^ 2))⁻¹) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hsq, mul_inv_cancel₀ hsq, one_mul]
    rw [hdiag, mul_one]; exact Unitary.coe_mul_star_self Uw
  have hR_inv1 : R * Rinv = 1 := by
    dsimp [R, Rinv]; rw [unitary_conj_mul]
    have hdiag : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
      have hsq : Real.sqrt (1 - μ i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hμ_sq_lt i)).ne'
      norm_cast; exact inv_mul_cancel₀ hsq
    rw [hdiag, mul_one]; exact Unitary.coe_mul_star_self Uw
  have hR_inv2 : Rinv * R = 1 := by
    dsimp [R, Rinv]; rw [unitary_conj_mul]
    have hdiag : Dinv * D = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
      have hsq : Real.sqrt (1 - μ i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hμ_sq_lt i)).ne'
      norm_cast; exact mul_inv_cancel₀ hsq
    rw [hdiag, mul_one]; exact Unitary.coe_mul_star_self Uw
  have hR_unit : IsUnit R := ⟨⟨R, Rinv, hR_inv1, hR_inv2⟩, rfl⟩
  set M : Matrix n n ℂ := Rᴴ * V * R
  have hM_psd : M.PosSemidef := hV_psd.conjTranspose_mul_mul_same R
  have hRAR : R * A * R = 1 - M := by
    have hA_eq : A = B - V := by dsimp [A, B, V, variance]; abel
    rw [hA_eq, mul_sub, sub_mul, hRBR]
    dsimp [M]; rw [hR_adj]
  have hRAR_pd : (1 - M).PosDef := by
    rw [← hRAR]
    have hRstar : star R = R := hR_adj
    have := hR_unit.posDef_star_left_conjugate_iff (x := A) |>.mpr hA_pd
    rwa [hRstar] at this
  let ν := hM_psd.isHermitian.eigenvalues
  have hν_nn : ∀ k, 0 ≤ ν k := hM_psd.eigenvalues_nonneg
  have hν_lt : ∀ k, ν k < 1 := by
    let Um := hM_psd.isHermitian.eigenvectorUnitary
    have hconj : Unitary.conjStarAlgAut ℂ _ (star Um) M = diagonal (fun k => (ν k : ℂ)) := by
      simpa [Um, Function.comp_def] using hM_psd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    have hUm_unit : IsUnit (Um : Matrix n n ℂ) :=
      ⟨⟨Um, star Um, Unitary.coe_mul_star_self Um, Unitary.coe_star_mul_self Um⟩, rfl⟩
    have hdiag_pd : (diagonal (fun k => ((1 - ν k : ℝ) : ℂ))).PosDef := by
      have heq : diagonal (fun k => ((1 - ν k : ℝ) : ℂ)) =
          star (Um : Matrix n n ℂ) * (1 - M) * (Um : Matrix n n ℂ) := by
        have hsub : diagonal (fun k => ((1 - ν k : ℝ) : ℂ)) =
            Unitary.conjStarAlgAut ℂ _ (star Um) (1 - M) := by
          rw [map_sub, map_one, hconj]
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hsub, Unitary.conjStarAlgAut_star_apply]
      rw [heq]
      exact hUm_unit.posDef_star_left_conjugate_iff (x := 1 - M) |>.mpr hRAR_pd
    intro k
    have hk := posDef_diagonal_iff.mp hdiag_pd k
    rw [Complex.zero_lt_real] at hk
    linarith
  have hdet_1M : det (1 - M) = ((∏ k, (1 - ν k) : ℝ) : ℂ) := by
    let Um := hM_psd.isHermitian.eigenvectorUnitary
    have hM_spec : M = (Um : Matrix n n ℂ) * diagonal (fun k => (ν k : ℂ)) * star (Um : Matrix n n ℂ) := by
      simpa [Um, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM_psd.isHermitian.spectral_theorem
    have h1_eq : (1 : Matrix n n ℂ) = (Um : Matrix n n ℂ) * 1 * star (Um : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self Um).symm
    conv_lhs => rw [hM_spec, h1_eq]
    rw [← sub_mul, ← mul_sub, unitary_conj_det]
    have h1d : (1 : Matrix n n ℂ) - diagonal (fun k => (ν k : ℂ)) =
        diagonal (fun k => ((1 - ν k : ℝ) : ℂ)) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext k; simp
    rw [h1d, det_diagonal]
    push_cast; rfl
  have hdetB_re : (det B).re = ∏ k, (1 - μ k ^ 2) := by
    rw [hB_spec, unitary_conj_det, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hdetB_ne : det B ≠ 0 := by
    have hpos : 0 < (det B).re := by
      rw [hdetB_re]; exact Finset.prod_pos fun k _ => hμ_sq_lt k
    intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have hB_det_unit : IsUnit B.det := IsUnit.mk0 B.det hdetB_ne
  have hdet_qSim : det (1 - qSim w Z) = ((∏ k, (1 - ν k) : ℝ) : ℂ) := by
    have h_eq : 1 - qSim w Z = B⁻¹ * A := by
      symm
      calc B⁻¹ * A = B⁻¹ * (B - V) := by rw [show A = B - V by dsimp [A, B, V, S, W, variance]; abel]
        _ = B⁻¹ * B - B⁻¹ * V := mul_sub _ _ _
        _ = 1 - qSim w Z := by rw [nonsing_inv_mul _ hB_det_unit]; rfl
    have hdetR_sq : det R * det R = (det B)⁻¹ := by
      have h1 := congrArg det hRBR
      rw [det_mul, det_mul, det_one] at h1
      calc det R * det R = (det R * det R) * (det B * (det B)⁻¹) := by
            rw [mul_inv_cancel₀ hdetB_ne, mul_one]
        _ = (det R * det B * det R) * (det B)⁻¹ := by ring
        _ = (det B)⁻¹ := by rw [h1, one_mul]
    have hdet_inv : det B⁻¹ = (det B)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv₀ hdetB_ne, ← det_mul, nonsing_inv_mul _ hB_det_unit, det_one]
    rw [h_eq, det_mul, hdet_inv, ← hdetR_sq]
    have hdet_RAR : (det R * det R) * det A = det (R * A * R) := by
      calc (det R * det R) * det A = det R * det A * det R := by ring
        _ = det (R * A) * det R := by rw [det_mul R A]
        _ = det (R * A * R) := by rw [det_mul (R * A) R]
    rw [hdet_RAR, hRAR, hdet_1M]
  have hdetIQ_eq : detIQ w Z = ∏ k, (1 - ν k) := by
    dsimp [detIQ]; rw [hdet_qSim, Complex.ofReal_re]
  have hdetIQ_pos : 0 < detIQ w Z := by
    rw [hdetIQ_eq]
    exact Finset.prod_pos fun k _ => by linarith [hν_lt k]
  have hdetGap_eq : detGap w Z = ∑ k, -Real.log (1 - ν k) := by
    dsimp [detGap]
    rw [hdetIQ_eq, Real.log_prod fun k _ => (by linarith [hν_lt k] : 1 - ν k ≠ 0),
      ← Finset.sum_neg_distrib]
  have h_harnackW : harnackQuot W = Real.exp (Phi W) := by
    have h1W : 1 - W = (Uw : Matrix n n ℂ) * diagonal (fun k => ((1 - μ k : ℝ) : ℂ)) * star (Uw : Matrix n n ℂ) := by
      have h1_eq : (1 : Matrix n n ℂ) = (Uw : Matrix n n ℂ) * 1 * star (Uw : Matrix n n ℂ) := by
        rw [mul_one]; exact (Unitary.coe_mul_star_self Uw).symm
      conv_lhs => rw [h1_eq, hW_spec]
      rw [← sub_mul, ← mul_sub]
      congr 2
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext k; simp
    have hdet1W : det (1 - W) = ((∏ k, (1 - μ k) : ℝ) : ℂ) := by
      rw [h1W, unitary_conj_det, det_diagonal]; push_cast; rfl
    have hns1W : Complex.normSq (det (1 - W)) = ∏ k, (1 - μ k) ^ 2 := by
      rw [hdet1W, Complex.normSq_ofReal, ← sq, Finset.prod_pow]
    dsimp [harnackQuot]
    rw [hdetB_re, hns1W, phi_eq_sum_harnackF_eigenvalues hW_psd, Real.exp_sum]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk := hW_eigs k
    have hp : 0 < 1 + μ k := by linarith [le_trans ha hk.1]
    have hm : 0 < 1 - μ k := by linarith [lt_of_le_of_lt hk.2 hρ]
    rw [harnackF, Real.exp_log (div_pos hp hm)]
    field_simp [hp.ne', hm.ne']
    ring
  have hlogGap_eq : logGap w Z = (avgPhi w Z - Phi W) + detGap w Z := by
    have hB_real : det B = ((det B).re : ℂ) := by
      rw [hdetB_re, hB_spec, unitary_conj_det, det_diagonal]
      push_cast; rfl
    have hA_eq_det : (det A).re = (det B).re * detIQ w Z := by
      have hdet_S : det A = det B * det (1 - qSim w Z) := by
        have h_eq : A = B * (1 - qSim w Z) := by
          dsimp [qSim, A, B, V, S, W]
          rw [mul_sub, mul_one, ← mul_assoc, mul_nonsing_inv _ hB_det_unit, one_mul]
          dsimp [variance]; abel
        rw [h_eq, det_mul]
      conv_lhs => rw [hdet_S, hB_real, hdet_qSim, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hdetIQ_eq]
    have hratio : ratioR w Z = harnackQuot W * detIQ w Z := by
      dsimp [ratioR, harnackQuot]
      change (det A).re / Complex.normSq (det (1 - W)) = _
      rw [hA_eq_det, mul_div_assoc]
      ring
    have h_hq_pos : 0 < harnackQuot W := by rw [h_harnackW]; exact Real.exp_pos _
    dsimp [logGap]
    rw [hratio, Real.log_mul h_hq_pos.ne' hdetIQ_pos.ne', h_harnackW, Real.log_exp]
    dsimp [detGap]
    ring
  -- Step 3: detGap >= sum ν >= (1/(1-a^2)) * tr V
  have h_log_ge : ∑ k, ν k ≤ detGap w Z := by
    rw [hdetGap_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk1 : 0 < 1 - ν k := by linarith [hν_lt k]
    linarith [Real.log_le_sub_one_of_pos hk1]
  have h_trM_eq : ∑ k, ν k = (trace M).re := by
    rw [hM_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [ν]
  have h_trM_ge : 1 / (1 - a ^ 2) * (trace V).re ≤ (trace M).re := by
    have hDD : D * D = diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1; ext k
      have hpos := hμ_sq_lt k
      dsimp [d]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    have hRR : R * R = (Uw : Matrix n n ℂ) * diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) *
        star (Uw : Matrix n n ℂ) := by
      dsimp [R]; rw [unitary_conj_mul, hDD]
    have htrM : trace M = trace (diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) *
        (star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ))) := by
      dsimp [M]; rw [hR_adj, trace_mul_cycle, hRR]
      calc trace ((Uw : Matrix n n ℂ) * diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) *
              star (Uw : Matrix n n ℂ) * V)
          = trace ((Uw : Matrix n n ℂ) * (diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) *
              (star (Uw : Matrix n n ℂ) * V))) := by simp only [mul_assoc]
        _ = trace (diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) * (star (Uw : Matrix n n ℂ) * V) *
              (Uw : Matrix n n ℂ)) := trace_mul_comm _ _
        _ = trace (diagonal (fun k => (((1 - μ k ^ 2)⁻¹ : ℝ) : ℂ)) *
              (star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ))) := by simp only [mul_assoc]
    have hV_conj_psd : (star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ)).PosSemidef := by
      simpa [star_eq_conjTranspose] using hV_psd.conjTranspose_mul_mul_same (Uw : Matrix n n ℂ)
    have hUw_ms : (Uw : Matrix n n ℂ) * star (Uw : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self Uw
    have h_trV_eq : (trace V).re =
        ∑ k, ((star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ)) k k).re := by
      have : trace (star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ)) = trace V := by
        rw [trace_mul_cycle, hUw_ms, one_mul]
      rw [← this]; simp [trace, Complex.re_sum]
    rw [htrM, h_trV_eq, Finset.mul_sum]
    simp only [trace, diag, diagonal_mul, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_nn : 0 ≤ ((star (Uw : Matrix n n ℂ) * V * (Uw : Matrix n n ℂ)) k k).re := by
      have h0 := hV_conj_psd.diag_nonneg (i := k)
      rw [Complex.nonneg_iff] at h0
      exact h0.1
    have hk_eigs := hW_eigs k
    have h_inv_le : (1 - a ^ 2)⁻¹ ≤ (1 - μ k ^ 2)⁻¹ := by
      rw [inv_le_inv₀ ha_sq_pos (hμ_sq_lt k)]
      nlinarith [ha, hk_eigs.1]
    rw [Complex.re_ofReal_mul, one_div]
    exact mul_le_mul_of_nonneg_right h_inv_le hk_nn
  have h_detGap_ge : 1 / (1 - a ^ 2) * (trace V).re ≤ detGap w Z := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [sum_frobSq_eq_trace_variance w Z h]; linarith
  · constructor
    · intro heq
      rw [sum_frobSq_eq_trace_variance w Z h] at heq
      have h_sum_nu_eq : ∑ k, ν k = detGap w Z := by linarith
      have h_sum_diff : ∑ k, (-Real.log (1 - ν k) - ν k) = 0 := by
        rw [Finset.sum_sub_distrib, ← hdetGap_eq, h_sum_nu_eq, sub_self]
      have h_diff_nn : ∀ k ∈ (Finset.univ : Finset n), 0 ≤ -Real.log (1 - ν k) - ν k := by
        intro k _
        have hk1 : 0 < 1 - ν k := by linarith [hν_lt k]
        linarith [Real.log_le_sub_one_of_pos hk1]
      have h_each_zero := (Finset.sum_eq_zero_iff_of_nonneg h_diff_nn).mp h_sum_diff
      have h_nu_zero : ∀ k, ν k = 0 := by
        intro k
        have hk0 : -Real.log (1 - ν k) - ν k = 0 := h_each_zero k (Finset.mem_univ k)
        have hk1 : 0 < 1 - ν k := by linarith [hν_lt k]
        by_contra hne
        have h1ne : 1 - ν k ≠ 1 := fun h1 => hne (by linarith)
        have hlt := Real.log_lt_sub_one_of_pos hk1 h1ne
        linarith
      have h_sum_nu_0 : ∑ k, ν k = 0 := by simp [h_nu_zero]
      have h_trV_le0 : 1 / (1 - a ^ 2) * (trace V).re ≤ 0 := by linarith
      have h_inv_pos : 0 < 1 / (1 - a ^ 2) := div_pos one_pos ha_sq_pos
      have h_trV_nn : 0 ≤ (trace V).re := by
        rw [← sum_frobSq_eq_trace_variance w Z h]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (frobSq_nonneg _)
      have h_trV_0 : (trace V).re = 0 := by nlinarith
      rw [← sum_frobSq_eq_trace_variance w Z h] at h_trV_0
      have h_each_i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (h.pos i).le (frobSq_nonneg _)).mp h_trV_0
      have hZi_eq_W : ∀ i, Z i = W := by
        intro i
        have hi0 := h_each_i i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi0 with hw0 | hf0
        · exact absurd hw0 (h.pos i).ne'
        · exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp hf0)
      intro i j
      rw [hZi_eq_W i, hZi_eq_W j]
    · intro hconst
      obtain ⟨i₀, _⟩ := hm_ne
      have hZi_eq : ∀ i, Z i = Z i₀ := fun i => hconst i i₀
      have hW_eq : W = Z i₀ := by
        dsimp [W, wMean]
        simp_rw [hZi_eq]
        rw [← Finset.sum_smul, h.sum_one, one_smul]
      have hsub0 : ∀ i, Z i - W = 0 := fun i => by rw [hZi_eq i, hW_eq, sub_self]
      have hLHS0 : (1 / (1 - a ^ 2) + 2 * a / (1 - a ^ 2) ^ 2) * ∑ i, w i * frobSq (Z i - W) = 0 := by
        simp [hsub0, frobSq]
      have hV0 : V = 0 := by
        dsimp [V]
        rw [variance_eq_sum w Z h]
        have hsub0' : ∀ i, Z i - wMean w Z = 0 := hsub0
        simp_rw [hsub0', conjTranspose_zero, mul_zero, smul_zero, Finset.sum_const_zero]
      have hS_eq : S = Wᴴ * W := by
        have : V = S - Wᴴ * W := rfl
        rw [hV0] at this
        exact sub_eq_zero.mp this.symm
      have hR_eq : ratioR w Z = harnackQuot W := by
        change (det (1 - S)).re / Complex.normSq (det (1 - W)) = _
        rw [hS_eq]
        rfl
      have havg : avgPhi w Z = Phi W := by
        dsimp [avgPhi]
        simp_rw [hZi_eq, hW_eq]
        rw [← Finset.sum_mul, h.sum_one, one_mul]
      rw [hLHS0]
      dsimp [logGap]
      rw [hR_eq, h_harnackW, Real.log_exp, havg, sub_self]
