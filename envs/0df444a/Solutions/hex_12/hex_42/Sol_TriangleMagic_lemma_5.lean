-- Prove2me | solution 1 for TriangleMagic.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:28.36426+00:00
-- url     : https://prove2.me/submissions/db0e02b6-1466-4e50-ad26-742deb69859e

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

open TriangleMagic

namespace L5

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma trace_mul_self_re (B : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    (B * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : B j i = star (B i j) := (hB.apply j i).symm
  rw [h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cs_bound (B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ (B *ᵥ v)).re ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : (star v ⬝ᵥ (B *ᵥ v)).re ≤ ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) := by
    calc (star v ⬝ᵥ (B *ᵥ v)).re ≤ ‖star v ⬝ᵥ (B *ᵥ v)‖ := Complex.re_le_norm _
      _ = ‖∑ i, ∑ j, star (v i) * (B i j * v j)‖ := by
          simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      _ ≤ ∑ i, ‖∑ j, star (v i) * (B i j * v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (v i) * (B i j * v j)‖ := by
          apply Finset.sum_le_sum; intro i _; exact norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) := by
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          rw [norm_mul, norm_mul, norm_star]; ring
  have h2 : ∑ i, ∑ j, ‖B i j‖ * (‖v i‖ * ‖v j‖) ≤
      Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => ‖B i j‖ * (‖v i‖ * ‖v j‖)),
      ← Fintype.sum_prod_type' (fun i j => ‖B i j‖ ^ 2)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => ‖B p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
    have hg : ∑ p : ι × ι, (‖v p.1‖ * ‖v p.2‖) ^ 2 = (∑ i, ‖v i‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type' (fun i j => (‖v i‖ * ‖v j‖) ^ 2), sq (∑ i, ‖v i‖ ^ 2),
        Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [hg] at hcs
    have hnn : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hA : 0 ≤ ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    calc ∑ p : ι × ι, ‖B p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖)
        ≤ |∑ p : ι × ι, ‖B p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖)| := le_abs_self _
      _ ≤ Real.sqrt ((∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) ^ 2) :=
          Real.abs_le_sqrt hcs
      _ = Real.sqrt (∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
          rw [Real.sqrt_mul hA, Real.sqrt_sq hnn]
  linarith

lemma psd_of (ρ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian)
    (h : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re) : ρ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hρ (fun v => ?_)
  have him := hρ.im_star_dotProduct_mulVec_self v
  rw [Complex.nonneg_iff]
  exact ⟨h v, by simpa using him.symm⟩

lemma star_dot_self (v : ι → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring


lemma alg1 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) (hs1 : s ≤ 1 / d) :
    s / r * (τ / d + r) ≤ (1 + s / r * τ) / d := by
  have e : s / r * (τ / d + r) = s / r * τ / d + s := by
    field_simp
  have e2 : (1 + s / r * τ) / d = 1 / d + s / r * τ / d := by ring
  rw [e, e2]; linarith

lemma alg2 (d τ r s : ℝ) (hd : 0 < d) :
    (1 + s / r * τ) / d * d - s / r * τ = 1 := by
  field_simp; ring

lemma alg3 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ((1 + s / r * τ) / d) ^ 2 * d - 2 * ((1 + s / r * τ) / d) *
      (s / r) * τ + (s / r) ^ 2 * (r ^ 2 + τ ^ 2 / d) = 1 / d + s ^ 2 := by
  field_simp
  ring

lemma alg4 (d τ r s : ℝ) (hd : 0 < d) (hr : 0 < r) :
    (1 + s / r * τ) / d * τ - s / r * (r ^ 2 + τ ^ 2 / d) = τ / d - s * r := by
  field_simp
  ring

lemma alg5 (d : ℝ) (hd1 : 2 ≤ d) : 1 / d + 1 / (d * (2 * d - 1)) = 1 / (d - 1 / 2) := by
  have h1 : 2 * d - 1 ≠ 0 := by linarith
  have h2 : d ≠ 0 := by linarith
  have h3 : d - 1 / 2 ≠ 0 := by linarith
  have h4 : d * (2 * d - 1) ≠ 0 := mul_ne_zero h2 h1
  rw [div_add_div _ _ h2 h4, div_eq_div_iff (mul_ne_zero h2 h4) h3]
  ring

lemma real_key (d τ q : ℝ) (hd1 : 2 ≤ d) (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (H : ∀ s : ℝ, 0 < s → s ≤ 1 / d → s ^ 2 < 1 / (d * (2 * d - 1)) →
      s * Real.sqrt q ≤ τ / d) :
    q ≤ (2 * d - 1) * τ ^ 2 / d := by
  have hdpos : 0 < d := by linarith
  have h2d1 : 0 < 2 * d - 1 := by linarith
  have h2d : 0 < d * (2 * d - 1) := mul_pos hdpos h2d1
  by_contra hlt
  push_neg at hlt
  have hq_pos : 0 < q :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg h2d1.le (sq_nonneg _)) hdpos.le) hlt
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  set smax : ℝ := 1 / Real.sqrt (d * (2 * d - 1)) with hsmax_def
  set s0 : ℝ := τ / (d * Real.sqrt q) with hs0_def
  have hsmax_pos : 0 < smax := by positivity
  have hs0_nn : 0 ≤ s0 := by positivity
  have hsmax_sq : smax ^ 2 = 1 / (d * (2 * d - 1)) := by
    rw [hsmax_def, div_pow, Real.sq_sqrt h2d.le, one_pow]
  have hs0_sq : s0 ^ 2 = τ ^ 2 / (d ^ 2 * q) := by
    rw [hs0_def, div_pow, mul_pow, Real.sq_sqrt hq_pos.le]
  have hs0_lt : s0 < smax := by
    have : s0 ^ 2 < smax ^ 2 := by
      rw [hs0_sq, hsmax_sq, div_lt_div_iff₀ (by positivity) h2d]
      have h' : (2 * d - 1) * τ ^ 2 < q * d := by
        rw [div_lt_iff₀ hdpos] at hlt; linarith
      have e : τ ^ 2 * (d * (2 * d - 1)) = d * ((2 * d - 1) * τ ^ 2) := by ring
      have e2 : 1 * (d ^ 2 * q) = d * (q * d) := by ring
      rw [e, e2]
      exact mul_lt_mul_of_pos_left h' hdpos
    exact (pow_lt_pow_iff_left₀ hs0_nn hsmax_pos.le (by norm_num)).mp this
  have hsmax_le : smax ≤ 1 / d := by
    rw [hsmax_def]
    apply one_div_le_one_div_of_le hdpos
    have := mul_nonneg hdpos.le (by linarith : (0:ℝ) ≤ d - 1)
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hdpos.le).symm
      _ ≤ Real.sqrt (d * (2 * d - 1)) := Real.sqrt_le_sqrt (by nlinarith)
  set s : ℝ := (s0 + smax) / 2 with hs_def
  have hs_gt : s0 < s := by rw [hs_def]; linarith
  have hs_lt : s < smax := by rw [hs_def]; linarith
  have hs_pos : 0 < s := by linarith
  have hs2 : s ^ 2 < 1 / (d * (2 * d - 1)) := by
    rw [← hsmax_sq]
    exact pow_lt_pow_left₀ hs_lt hs_pos.le (by norm_num)
  have h := H s hs_pos (by linarith) hs2
  have : s ≤ s0 := by
    rw [hs0_def, le_div_iff₀ (by positivity)]
    have e : s * (d * Real.sqrt q) = (s * Real.sqrt q) * d := by ring
    rw [e]
    have := (le_div_iff₀ hdpos).mp h
    linarith
  linarith

lemma real_final (d τ q P : ℝ) (hd1 : 2 ≤ d) (hτ : 0 ≤ τ) (hPq : P = q + τ ^ 2 / d)
    (hkey : q ≤ (2 * d - 1) * τ ^ 2 / d) (hP : 0 < P) :
    1 / Real.sqrt 2 ≤ τ / Real.sqrt P := by
  have hdpos : 0 < d := by linarith
  have hP_le : P ≤ 2 * τ ^ 2 := by
    rw [hPq]
    have : (2 * d - 1) * τ ^ 2 / d + τ ^ 2 / d = 2 * τ ^ 2 := by field_simp; ring
    linarith
  have hτ_pos : 0 < τ := by
    rcases lt_or_eq_of_le hτ with h | h
    · exact h
    · exfalso; rw [← h] at hP_le; linarith
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hP), one_mul]
  calc Real.sqrt P ≤ Real.sqrt (2 * τ ^ 2) := Real.sqrt_le_sqrt hP_le
    _ = τ * Real.sqrt 2 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hτ_pos.le, mul_comm]

end L5

open L5 Matrix

theorem solution (n : ℕ) (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (W : Mat n) (hW : IsMagicWitness W) (hW0 : W ≠ 0) :
    1 / Real.sqrt 2 ≤ W.trace.re / Real.sqrt (purity W) := by
  classical
  obtain ⟨hWH, hWS⟩ := hW
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = (2 : ℝ) ^ n := ⟨_, rfl⟩
  rw [← hd_def] at hr
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = d := by
    rw [hd_def]; simp
  have hd1 : 2 ≤ d := by
    rw [hd_def]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hdpos : 0 < d := by linarith
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = W.trace.re := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : ℝ, P = purity W := ⟨_, rfl⟩
  rw [← hτ_def, ← hP_def]
  have hWW : (W * W).trace.re = P := by rw [hP_def, purity, ovl]
  -- the trace of `W` is real
  have htrW : W.trace = (τ : ℂ) := by
    apply Complex.ext
    · simp [hτ_def]
    · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i _
      have := hWH.apply i i
      have h2 : (starRingEnd ℂ) (W i i) = W i i := this
      exact Complex.conj_eq_iff_im.mp h2
  have hP_sum : P = ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
    rw [← hWW, trace_mul_self_re W hWH]
  have hP_pos : 0 < P := by
    rw [hP_sum]
    by_contra hle
    push_neg at hle
    apply hW0
    ext i j
    have hnn : ∀ i j, 0 ≤ ‖W i j‖ ^ 2 := fun i j => sq_nonneg _
    have hzero : ∑ i, ∑ j, ‖W i j‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hnn i j))).mp hzero i (Finset.mem_univ _)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp this j (Finset.mem_univ _)
    simpa using this
  -- the traceless part `W₀`
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = τ / d := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀_def⟩ : ∃ W₀ : Mat n, W₀ = W - (c : ℂ) • (1 : Mat n) := ⟨_, rfl⟩
  have hW₀H : W₀.IsHermitian := by
    rw [hW₀_def]
    apply hWH.sub
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = P - τ ^ 2 / d := ⟨_, rfl⟩
  have hq_eq : ∑ i, ∑ j, ‖W₀ i j‖ ^ 2 = q := by
    rw [← trace_mul_self_re W₀ hW₀H]
    have hexp : W₀ * W₀ = W * W - ((2 * c : ℝ) : ℂ) • W + ((c ^ 2 : ℝ) : ℂ) • (1 : Mat n) := by
      rw [hW₀_def]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      module
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, htrW]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re, Complex.ofReal_re]
    rw [hcard, hWW, hq_def, hc_def]
    field_simp
    ring
  have hq_nn : 0 ≤ q := by
    rw [← hq_eq]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hPq : P = q + τ ^ 2 / d := by rw [hq_def]; ring
  -- key quadratic-form bound
  have hbound : ∀ v : (Fin n → Bool) → ℂ,
      (star v ⬝ᵥ (W *ᵥ v)).re ≤ (c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2 := by
    intro v
    have h1 : W = W₀ + (c : ℂ) • (1 : Mat n) := by rw [hW₀_def]; abel
    have h2 : (star v ⬝ᵥ (W *ᵥ v)).re = (star v ⬝ᵥ (W₀ *ᵥ v)).re + c * ∑ i, ‖v i‖ ^ 2 := by
      conv_lhs => rw [h1]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, star_dot_self, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re]
    have h3 := cs_bound W₀ v
    rw [hq_eq] at h3
    rw [h2, add_mul]
    linarith
  -- test states `a • 1 - b • W`
  have hHerm : ∀ a b : ℝ, (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W).IsHermitian := by
    intro a b
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hWH.eq, Complex.star_def, Complex.conj_ofReal]
  have hdens : ∀ a b : ℝ, 0 ≤ b → b * (c + Real.sqrt q) ≤ a →
      a * d - b * τ = 1 → IsDensity (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) := by
    intro a b hb hab htr
    constructor
    · apply psd_of _ (hHerm a b)
      intro v
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, star_dot_self, Complex.sub_re,
        smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
      have h1 := hbound v
      have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hb
      have h3 := mul_le_mul_of_nonneg_right hab hS
      have e : b * ((c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2) =
          b * (c + Real.sqrt q) * ∑ i, ‖v i‖ ^ 2 := by ring
      linarith
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htrW]
      apply Complex.ext
      · simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.natCast_re,
          Complex.ofReal_re, Complex.one_re]
        rw [hcard]; linarith
      · simp only [Complex.sub_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, Complex.one_im]
        ring
  have hpur : ∀ a b : ℝ, purity (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) =
      a ^ 2 * d - 2 * a * b * τ + b ^ 2 * P := by
    intro a b
    have hexp : (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) * (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) =
        ((a ^ 2 : ℝ) : ℂ) • (1 : Mat n) - ((2 * a * b : ℝ) : ℂ) • W + ((b ^ 2 : ℝ) : ℂ) • (W * W) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      push_cast
      module
    rw [purity, ovl, hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, htrW]
    simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re, Complex.ofReal_re]
    rw [hcard, hWW]
  have hovl : ∀ a b : ℝ, ovl W (((a : ℂ) • (1 : Mat n)) - (b : ℂ) • W) = a * τ - b * P := by
    intro a b
    rw [ovl, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, htrW]
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [hWW]
  -- states of small purity are stabilizer mixtures
  have hbdd : BddBelow {p : ℝ | ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧
      p = purity ρ} := by
    refine ⟨0, ?_⟩
    rintro p ⟨ρ, hρ, -, rfl⟩
    rw [purity, ovl, trace_mul_self_re ρ hρ.1.1]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hmem : ∀ ρ : Mat n, IsDensity ρ → purity ρ < 1 / (d - 1 / 2) → 0 ≤ ovl W ρ := by
    intro ρ hρ hp
    apply hWS
    by_contra hns
    have hle : minMagicPurity n ≤ purity ρ := csInf_le hbdd ⟨ρ, hρ, hns, rfl⟩
    rw [hr] at hle
    linarith
  have hdlt : 1 / d < 1 / (d - 1 / 2) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  -- Step A: `Tr W ≥ 0`
  have hτ_nn : 0 ≤ τ := by
    have hρ := hdens (1 / d) 0 le_rfl (by rw [zero_mul]; positivity) (by field_simp; ring)
    have hp : purity (((1 / d : ℝ) : ℂ) • (1 : Mat n) - ((0 : ℝ) : ℂ) • W) < 1 / (d - 1 / 2) := by
      rw [hpur]
      have : (1 / d) ^ 2 * d - 2 * (1 / d) * 0 * τ + 0 ^ 2 * P = 1 / d := by field_simp; ring
      rw [this]; exact hdlt
    have h := hmem _ hρ hp
    rw [hovl] at h
    have e : 1 / d * τ - 0 * P = τ / d := by ring
    rw [e] at h
    exact (div_nonneg_iff.mp h).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hdpos))
  -- Step B: test states along the traceless direction
  have H : ∀ s : ℝ, 0 < s → s ≤ 1 / d → s ^ 2 < 1 / (d * (2 * d - 1)) →
      s * Real.sqrt q ≤ τ / d := by
    intro s hs hs1 hs2
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · rw [← hq0, Real.sqrt_zero, mul_zero]; positivity
    obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.sqrt q := ⟨_, rfl⟩
    have hr_pos : 0 < r := by rw [hr_def]; exact Real.sqrt_pos.mpr hq_pos
    have hPr : P = r ^ 2 + τ ^ 2 / d := by rw [hPq, hr_def, Real.sq_sqrt hq_pos.le]
    rw [← hr_def]
    have hρ := hdens ((1 + s / r * τ) / d) (s / r) (by positivity)
      (by rw [hc_def, ← hr_def]; exact alg1 d τ r s hdpos hr_pos hs1) (alg2 d τ r s hdpos)
    have hp := hpur ((1 + s / r * τ) / d) (s / r)
    rw [hPr, alg3 d τ r s hdpos hr_pos] at hp
    have hp' : purity ((((1 + s / r * τ) / d : ℝ) : ℂ) • (1 : Mat n) -
        ((s / r : ℝ) : ℂ) • W) < 1 / (d - 1 / 2) := by
      rw [hp, ← alg5 d hd1]; linarith
    have h := hmem _ hρ hp'
    rw [hovl, hPr, alg4 d τ r s hdpos hr_pos] at h
    linarith
  exact real_final d τ q P hd1 hτ_nn hPq (real_key d τ q hd1 hτ_nn hq_nn H) hP_pos
