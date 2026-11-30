-- Prove2me | solution 1 for RiemannSiegel.abs_norm_riemannZeta_critical_sub_mainSum_le
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T16:17:47.3728+00:00
-- url     : https://prove2.me/submissions/f786928f-0b12-430f-9125-493592b5a46e

import Mathlib
import Definitions.hex_94.hex_66.Def_ArdaRH65K_RS_B3
import Theorems.hex_63.hex_53.Thm_RSSeam_rs_Z_C0_seam

-- vendored from Solutions.Lib.SecondMoment
section Solutions_Lib_SecondMoment

/-!
Shared definitions for the second moment of ζ on the critical line (Littlewood), built on the
Riemann–Siegel formula `RSSeam.rs_Z_C0_seam`. With `N(t) = RSInt.rsNn t = ⌊√(t/2π)⌋` and
`θ(t) = RSInt.rsThetaMain t = (t/2) log(t/2π) − t/2 − π/8`:

* `Fz t = 2 Σ_{n ≤ N(t)} n^{-1/2} cos(θ(t) − t log n)`, the Riemann–Siegel main sum;
* `Dz t = Σ_{n ≤ N(t)} 1/n`, the diagonal;
* `Gz t = Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(t (log m − log n))`, diagonal included;
* `Xz t = Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(2θ(t) − t (log m + log n))`.

`Fz_sq` gives `Fz² = 2 Gz + 2 Xz`. `le_rsNn_iff` and `sum_Icc_rsNn` turn the moving cut `n ≤ N(t)`
into the indicator `2πn² ≤ t` over a fixed range, which is how sums and integrals are swapped.
-/

open Real Finset

namespace P2mLib.SecondMoment

/-- The Riemann–Siegel main sum `2 Σ_{n ≤ N(t)} n^{-1/2} cos(θ(t) − t log n)`. -/
noncomputable def Fz (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    Real.cos (RSInt.rsThetaMain t - t * Real.log n)

/-- The diagonal `Σ_{n ≤ N(t)} 1/n`. -/
noncomputable def Dz (t : ℝ) : ℝ := ∑ n ∈ Icc 1 (RSInt.rsNn t), 1 / (n : ℝ)

/-- `Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(t (log m − log n))`, diagonal included. -/
noncomputable def Gz (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 (RSInt.rsNn t), ∑ n ∈ Icc 1 (RSInt.rsNn t),
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))

/-- `Σ_{m,n ≤ N(t)} (mn)^{-1/2} cos(2θ(t) − t (log m + log n))`. -/
noncomputable def Xz (t : ℝ) : ℝ :=
  ∑ m ∈ Icc 1 (RSInt.rsNn t), ∑ n ∈ Icc 1 (RSInt.rsNn t),
    (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))

/-- `n ≤ N(t)` exactly when `2πn² ≤ t`. -/
lemma le_rsNn_iff (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : n ≤ RSInt.rsNn t ↔ 2 * π * (n : ℝ) ^ 2 ≤ t := by
  unfold RSInt.rsNn RSInt.rsAlpha
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg n) (by positivity),
    le_div_iff₀ (by positivity), mul_comm]

lemma rsNn_mono {s t : ℝ} (hst : s ≤ t) : RSInt.rsNn s ≤ RSInt.rsNn t := by
  unfold RSInt.rsNn RSInt.rsAlpha
  exact Nat.floor_le_floor (Real.sqrt_le_sqrt (by gcongr))

lemma rsNn_le_sqrt {t : ℝ} (ht : 0 ≤ t) : (RSInt.rsNn t : ℝ) ≤ Real.sqrt (t / (2 * π)) := by
  unfold RSInt.rsNn RSInt.rsAlpha
  exact Nat.floor_le (Real.sqrt_nonneg _)

/-- For `0 ≤ t ≤ T`, the sum up to `N(t)` is the sum up to `N(T)` with the indicator `2πn² ≤ t`. -/
lemma sum_Icc_rsNn {M : Type*} [AddCommMonoid M] (f : ℕ → M) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ∑ n ∈ Icc 1 (RSInt.rsNn t), f n =
      ∑ n ∈ Icc 1 (RSInt.rsNn T), if 2 * π * (n : ℝ) ^ 2 ≤ t then f n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.trans (rsNn_mono htT)⟩, (le_rsNn_iff n ht).1 h2⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (le_rsNn_iff n ht).2 h3⟩

/-- `Fz² = 2 Gz + 2 Xz` (product-to-sum). -/
lemma Fz_sq (t : ℝ) : Fz t ^ 2 = 2 * Gz t + 2 * Xz t := by
  unfold Fz Gz Xz
  have h4 : ∀ x : ℝ, (2 * x) ^ 2 = 4 * (x * x) := fun x => by ring
  rw [h4, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : Real.cos (RSInt.rsThetaMain t - t * Real.log m) *
      Real.cos (RSInt.rsThetaMain t - t * Real.log n) =
      (Real.cos (t * (Real.log m - Real.log n)) +
        Real.cos (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 := by
    rw [Real.cos_add_cos]
    have e1 : (t * (Real.log m - Real.log n) +
        (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 =
        RSInt.rsThetaMain t - t * Real.log n := by ring
    have e2 : (t * (Real.log m - Real.log n) -
        (2 * RSInt.rsThetaMain t - t * (Real.log m + Real.log n))) / 2 =
        -(RSInt.rsThetaMain t - t * Real.log m) := by ring
    rw [e1, e2, Real.cos_neg]; ring
  linear_combination (4 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) * h1

end P2mLib.SecondMoment

end Solutions_Lib_SecondMoment

-- vendored from Solutions.Lib.RiemannSiegelZeta
section Solutions_Lib_RiemannSiegelZeta

/-!
ζ on the critical line from the Riemann–Siegel formula `RSSeam.rs_Z_C0_seam`.

* `rs_approx`: for `t ≥ 509` with `0 < rsFrac t` and `cos(2π rsFrac t) ≠ 0`,
  `‖ζ(1/2+it)‖ = |R|` for a real `R` with `|R − Fz t| ≤ 9 t^{-1/4}` (`Fz` from `SecondMoment`).
* `pointwise_sq`: the same, squared: `|‖ζ‖² − Fz²| ≤ 18 |Fz| t^{-1/4} + 81 t^{-1/2}`.
* `bad_countable`: the excluded `t ≥ 509` form a countable set.

`psi_bound` (|Ψ| ≤ 2), the conjugation lemmas and `bad_countable` come from the accepted proof of
`LindelofHypothesis.moment_bound_of_k_le_two`.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics P2mLib.SecondMoment
open scoped Real ComplexConjugate

namespace P2mLib.RiemannSiegelZeta

section


lemma abs_sin_ge {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    have := Real.mul_le_sin h hx
    exact this.trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.mul_le_sin (neg_nonneg.2 h) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

lemma num_eq (p : ℝ) : Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) =
    Real.sin (2 * π * ((p - 1 / 4) * (p - 3 / 4))) := by
  rw [← Real.cos_sub_pi_div_two]
  congr 1; ring

theorem psi_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hc : Real.cos (2 * π * p) ≠ 0) :
    |RSInt.rsPsi p| ≤ 2 := by
  unfold RSInt.rsPsi
  rw [abs_div, div_le_iff₀ (abs_pos.2 hc), num_eq]
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hnum : |Real.sin (2 * π * ((p - 1 / 4) * (p - 3 / 4)))| ≤
      2 * π * (|p - 1 / 4| * |p - 3 / 4|) := by
    refine (Real.abs_sin_le_abs).trans ?_
    simp only [abs_mul, abs_two, abs_of_pos hpi, le_refl]
  rcases le_total p (1 / 2) with h | h
  · have hc' : Real.cos (2 * π * p) = Real.sin (2 * π * (1 / 4 - p)) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have hx : |2 * π * (1 / 4 - p)| ≤ π / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hs := abs_sin_ge hx
    rw [← hc'] at hs
    have e : |2 * π * (1 / 4 - p)| = 2 * π * |p - 1 / 4| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_sub_comm]
    rw [e] at hs
    have h34 : |p - 3 / 4| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have ha := abs_nonneg (p - 1 / 4)
    have : 2 / π * (2 * π * |p - 1 / 4|) = 4 * |p - 1 / 4| := by field_simp; ring
    rw [this] at hs
    calc _ ≤ 2 * π * (|p - 1 / 4| * |p - 3 / 4|) := hnum
      _ ≤ 2 * π * (|p - 1 / 4| * (3 / 4)) := by gcongr
      _ ≤ 2 * (4 * |p - 1 / 4|) := by nlinarith
      _ ≤ _ := by linarith
  · have hc' : Real.cos (2 * π * p) = Real.sin (2 * π * (p - 3 / 4)) := by
      rw [← Real.cos_sub_pi_div_two]
      have : 2 * π * (p - 3 / 4) - π / 2 = 2 * π * p - 2 * π := by ring
      rw [this, Real.cos_sub_two_pi]
    have hx : |2 * π * (p - 3 / 4)| ≤ π / 2 := by
      rw [abs_le]; constructor <;> nlinarith
    have hs := abs_sin_ge hx
    rw [← hc'] at hs
    have e : |2 * π * (p - 3 / 4)| = 2 * π * |p - 3 / 4| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    rw [e] at hs
    have h14 : |p - 1 / 4| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have ha := abs_nonneg (p - 3 / 4)
    have : 2 / π * (2 * π * |p - 3 / 4|) = 4 * |p - 3 / 4| := by field_simp; ring
    rw [this] at hs
    calc _ ≤ 2 * π * (|p - 1 / 4| * |p - 3 / 4|) := hnum
      _ ≤ 2 * π * ((3 / 4) * |p - 3 / 4|) := by gcongr
      _ ≤ 2 * (4 * |p - 3 / 4|) := by nlinarith
      _ ≤ _ := by linarith





lemma rsFrac_nonneg (t : ℝ) : 0 ≤ RSInt.rsFrac t := by
  unfold RSInt.rsFrac RSInt.rsNn RSInt.rsAlpha
  linarith [Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))]

lemma rsFrac_lt_one (t : ℝ) : RSInt.rsFrac t < 1 := by
  unfold RSInt.rsFrac RSInt.rsNn
  linarith [Nat.lt_floor_add_one (RSInt.rsAlpha t)]

lemma GammaR_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have h1 : -conj s / 2 = conj (-s / 2) := by simp [map_div₀, map_ofNat]
  have h2 : conj s / 2 = conj (s / 2) := by simp [map_div₀, map_ofNat]
  rw [h1, h2, Complex.cpow_conj _ _ (by simp [Complex.arg_ofReal_of_nonneg Real.pi_pos.le,
    Real.pi_ne_zero.symm])]
  simp

lemma completed_conj (s : ℂ) (h0 : s ≠ 0) (hre : 0 < s.re) :
    completedRiemannZeta (conj s) = conj (completedRiemannZeta s) := by
  have hc0 : conj s ≠ 0 := by simpa using h0
  have hre' : 0 < (conj s).re := by simpa using hre
  have e1 := riemannZeta_def_of_ne_zero h0
  have e2 := riemannZeta_def_of_ne_zero hc0
  have g1 := Gammaℝ_ne_zero_of_re_pos hre
  have g2 := Gammaℝ_ne_zero_of_re_pos hre'
  rw [eq_div_iff g1] at e1
  rw [eq_div_iff g2] at e2
  rw [← e1, ← e2, riemannZeta_conj, GammaR_conj, map_mul]

lemma completed_im_zero (t : ℝ) : (completedRiemannZeta ((1 / 2 : ℂ) + t * I)).im = 0 := by
  set s : ℂ := (1 / 2 : ℂ) + t * I
  have h0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this
  have hre : 0 < s.re := by simp [s]
  have hcs : conj s = 1 - s := by
    apply Complex.ext <;> simp [s]; norm_num
  have := completed_conj s h0 hre
  rw [hcs, completedRiemannZeta_one_sub] at this
  exact Complex.conj_eq_iff_im.1 this.symm
theorem bad_countable :
    (Set.Ici (509 : ℝ) ∩ {t : ℝ | ¬ (0 < RSInt.rsFrac t ∧ Real.cos (2 * π * RSInt.rsFrac t) ≠ 0)}).Countable := by
  have hc : (Set.range (fun N : ℕ => 2 * π * (N : ℝ) ^ 2) ∪
      Set.range (fun q : ℕ × ℤ => 2 * π * ((q.1 : ℝ) + (2 * q.2 + 1) / 4) ^ 2)).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  refine hc.mono ?_
  rintro t ⟨ht, hbad⟩
  simp only [Set.mem_Ici] at ht
  simp only [Set.mem_ofPred_eq, not_and_or, not_lt, not_not] at hbad
  have ht0 : 0 ≤ t / (2 * π) := by positivity
  have hα : t = 2 * π * ((RSInt.rsNn t : ℝ) + RSInt.rsFrac t) ^ 2 := by
    have : (RSInt.rsNn t : ℝ) + RSInt.rsFrac t = RSInt.rsAlpha t := by
      unfold RSInt.rsFrac; ring
    rw [this, RSInt.rsAlpha, Real.sq_sqrt ht0]
    field_simp
  rcases hbad with h | h
  · left
    have : RSInt.rsFrac t = 0 := le_antisymm h (rsFrac_nonneg t)
    refine ⟨RSInt.rsNn t, ?_⟩
    simp only
    rw [this, add_zero] at hα; exact hα.symm
  · right
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    have hp : RSInt.rsFrac t = (2 * k + 1) / 4 := by
      have hpi := Real.pi_pos
      field_simp at hk ⊢
      nlinarith
    refine ⟨(RSInt.rsNn t, k), ?_⟩
    simp only
    rw [hp] at hα; exact hα.symm





/-- Off the bad set, `‖ζ(1/2+it)‖ = |R|` for a real `R` within `9 t^{-1/4}` of `Fz t`. -/
lemma rs_approx (t : ℝ) (ht : 509 ≤ t) (hp : 0 < RSInt.rsFrac t)
    (hcos : Real.cos (2 * π * RSInt.rsFrac t) ≠ 0) :
    ∃ R : ℝ, ‖riemannZeta (1 / 2 + t * I)‖ = |R| ∧ |R - Fz t| ≤ 9 * t ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨M, φ, hM, hG, hφ, hb⟩ := RSSeam.rs_Z_C0_seam ht hp hcos
  set s : ℂ := (1 / 2 : ℂ) + t * I with hs
  have h0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this
  have enorm1 : ‖cexp (I * φ)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hz : ‖riemannZeta s‖ = |(completedRiemannZeta s).re / M| := by
    rw [riemannZeta_def_of_ne_zero h0, norm_div, hG, norm_mul, enorm1,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, abs_div, abs_of_pos hM]
    congr 1
    have := completed_im_zero t
    rw [← hs] at this
    conv_lhs => rw [← Complex.re_add_im (completedRiemannZeta s), this]
    simp
  refine ⟨(completedRiemannZeta s).re / M, hz, ?_⟩
  have hpos : (0 : ℝ) < t := by linarith
  set u := t ^ (-(1 / 4 : ℝ)) with hu
  have hu0 : 0 < u := by positivity
  -- the phase error: |2Σ a_n cos(φ - t log n) - Fz t| ≤ 2 t^{-1/2} ≤ 2u
  have hN : (RSInt.rsNn t : ℝ) ≤ Real.sqrt t := by
    refine (rsNn_le_sqrt hpos.le).trans (Real.sqrt_le_sqrt ?_)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hphase : |2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t| ≤ 2 * u := by
    unfold Fz
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_two]
    have hterm : ∀ n ∈ Finset.Icc 1 (RSInt.rsNn t), |(n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (φ - t * Real.log n) - (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (RSInt.rsThetaMain t - t * Real.log n)| ≤ 1 / t := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have ha : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
      have hc := Real.abs_cos_sub_cos_le (φ - t * Real.log n) (RSInt.rsThetaMain t - t * Real.log n)
      have : |φ - t * Real.log n - (RSInt.rsThetaMain t - t * Real.log n)| ≤ 1 / t := by
        rw [show φ - t * Real.log n - (RSInt.rsThetaMain t - t * Real.log n) =
          φ - RSInt.rsThetaMain t by ring]; exact hφ
      calc _ ≤ 1 * (1 / t) := by
            apply mul_le_mul ha (hc.trans this) (abs_nonneg _) zero_le_one
        _ = 1 / t := one_mul _
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hsq : Real.sqrt t / t ≤ u := by
      rw [hu, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one,
        ← Real.rpow_add hpos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have : (RSInt.rsNn t : ℝ) * (1 / t) ≤ u := by
      calc (RSInt.rsNn t : ℝ) * (1 / t) ≤ Real.sqrt t * (1 / t) := by gcongr
        _ = Real.sqrt t / t := by ring
        _ ≤ u := hsq
    linarith
  -- the Ψ correction: ≤ 4u
  have hpsi := psi_bound _ (rsFrac_nonneg t) (rsFrac_lt_one t) hcos
  have hscale : (t / (2 * π)) ^ (-(1 / 4 : ℝ)) ≤ 2 * u := by
    rw [Real.div_rpow hpos.le (by positivity), hu, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      neg_neg, mul_comm]
    gcongr
    calc (2 * π) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr; nlinarith [Real.pi_lt_four]
      _ = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsign : |(-1 : ℝ) ^ (RSInt.rsNn t + 1)| = 1 := by simp
  have hterm : |(-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
      RSInt.rsPsi (RSInt.rsFrac t)| ≤ 4 * u := by
    rw [abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (RSInt.rsPsi (RSInt.rsFrac t)),
      (by positivity : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(1 / 4 : ℝ)))]
  -- the RS remainder: 13/5 t^{-3/4} ≤ 3u
  have hrem : 13 / 5 * t ^ (-(3 / 4 : ℝ)) ≤ 3 * u := by
    have : t ^ (-(3 / 4 : ℝ)) ≤ u :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have := abs_sub_le ((completedRiemannZeta s).re / M)
    (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t))
    (Fz t)
  have h2 := abs_add_le (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t)
    ((-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t))
  have e : 2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) * RSInt.rsPsi (RSInt.rsFrac t) -
      Fz t = (2 * ∑ n ∈ Finset.Icc 1 (RSInt.rsNn t), (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      Real.cos (φ - t * Real.log n) - Fz t) +
      (-1 : ℝ) ^ (RSInt.rsNn t + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
        RSInt.rsPsi (RSInt.rsFrac t) := by ring
  rw [e] at this
  linarith

/-- Off the bad set, `|‖ζ‖² − F²| ≤ 18 |F| t^{-1/4} + 81 t^{-1/2}`. -/
lemma pointwise_sq (t : ℝ) (ht : 509 ≤ t) (hp : 0 < RSInt.rsFrac t)
    (hcos : Real.cos (2 * π * RSInt.rsFrac t) ≠ 0) :
    |‖riemannZeta (1 / 2 + t * I)‖ ^ 2 - Fz t ^ 2| ≤
      18 * |Fz t| * t ^ (-(1 / 4 : ℝ)) + 81 * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨R, hR, hb⟩ := rs_approx t ht hp hcos
  have hpos : (0 : ℝ) < t := by linarith
  have hu2 : t ^ (-(1 / 2 : ℝ)) = (t ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  rw [hR, sq_abs, hu2]
  set u := t ^ (-(1 / 4 : ℝ))
  have h1 : |R ^ 2 - Fz t ^ 2| = |R - Fz t| * |R + Fz t| := by
    rw [← abs_mul]; ring_nf
  have h2 : |R + Fz t| ≤ |R - Fz t| + 2 * |Fz t| := by
    calc |R + Fz t| = |(R - Fz t) + 2 * Fz t| := by ring_nf
      _ ≤ |R - Fz t| + |2 * Fz t| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two]
  rw [h1]
  have := abs_nonneg (R - Fz t)
  have := abs_nonneg (R + Fz t)
  calc |R - Fz t| * |R + Fz t| ≤ (9 * u) * (9 * u + 2 * |Fz t|) := by
        apply mul_le_mul hb (h2.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = 18 * |Fz t| * u + 81 * u ^ 2 := by ring

end

end P2mLib.RiemannSiegelZeta

end Solutions_Lib_RiemannSiegelZeta

/-!
`|ζ(1/2+it)| = |2 Σ_{n ≤ N} n^{-1/2} cos(θ(t) − t log n)| + O(t^{-1/4})` for `t ≥ 509` outside a
countable set, from the Riemann–Siegel formula with Gabcke's first correction
(`RSSeam.rs_Z_C0_seam`); `N = ⌊√(t/2π)⌋`, `θ(t) = (t/2) log(t/2π) − t/2 − π/8`.
-/

open Complex P2mLib.SecondMoment P2mLib.RiemannSiegelZeta

theorem solution :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t : ℝ, 509 ≤ t → t ∉ S →
      |‖riemannZeta (1 / 2 + t * Complex.I)‖ -
        abs (2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * Real.pi))⌋₊, (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.cos (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 - t * Real.log n))|
        ≤ 9 * t ^ (-(1 / 4 : ℝ)) := by
  refine ⟨_, bad_countable, fun t ht hS => ?_⟩
  have hgood : 0 < RSInt.rsFrac t ∧ Real.cos (2 * Real.pi * RSInt.rsFrac t) ≠ 0 := by
    by_contra hb; exact hS ⟨ht, hb⟩
  obtain ⟨R, hR, hb⟩ := rs_approx t ht hgood.1 hgood.2
  have hpos : (0 : ℝ) < t := by linarith
  have hF : Fz t = 2 * ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (t / (2 * Real.pi))⌋₊,
      (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.cos (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 - t * Real.log n) := by
    unfold Fz RSInt.rsNn RSInt.rsAlpha RSInt.rsThetaMain
    rw [Real.log_div hpos.ne' (by positivity)]
    congr 2; ext n; congr 2; ring
  rw [← hF, hR]
  exact (abs_abs_sub_abs_le_abs_sub R (Fz t)).trans hb
