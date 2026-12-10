-- Prove2me | Definitions.hex_f6.hex_50.Def_Helfgott_LGrowth
-- name    : Helfgott_LGrowth
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T02:59:55.574896+00:00
-- url     : https://prove2.me/theorems/f650f133-1db6-54b5-be6e-a8c25abdcd70
-- title:
--   Growth bounds for $L(s,\\chi)$ (both sides)
-- statement:
--   $L(s,\chi)$ 的增长与左侧界：`psum`/`Iint` 表示、$|S(t)|\le q+1$ 的部分求和、$L(s,\chi)=s\cdot I(s)$ 的积分表示与 $|L|$ 的多项式增长；左侧用函数方程所需的 Gamma/RootNumber 估计（$|\Gamma|\le\Gamma(\Re s)$、$\Gamma\le 24$、$|\sin z|\le e^{|\Im z|}$、$|\tau(\chi)|^2=N$ 对原特征）。

import Mathlib

open Finset Complex MeasureTheory Set Filter Asymptotics Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt Interval BigOperators

namespace TernaryGoldbach

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

/-- Sums over `ZMod N` as sums over `0 ≤ c < N`. -/
theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- **`|τ(χ)|² = N` for primitive `χ` mod `N`.** -/
theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    have h1 : ‖(ψ x : ℂ)‖ = 1 := by
      have e1 : (ψ x : ℂ) = (ZMod.toCircle x : ℂ) := by simp [ψ, ZMod.stdAddChar_apply]
      rw [e1]; exact Circle.norm_coe _
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj h1]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith
  -- first evaluation
  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]
  -- second evaluation
  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

end TernaryGoldbach


/-!
# Growth of `L(s, χ)` in `ℜs > 0` (`χ ≠ 1`)

`L(s, χ) = s ∫₁^∞ S(t) t^{-s-1} dt` for `ℜs > 0`, where `S(t) = Σ_{1 ≤ k ≤ t} χ(k)` (by the identity
theorem from `ℜs > 1`, where it is Abel summation), and `|S(t)| ≤ q + 1`. Hence
`|L(s, χ)| ≤ (q + 1)|s|/ℜs`.
-/

open Complex MeasureTheory Set Filter
open Finset (range Icc)

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

theorem sum_range_shift_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
  induction m with
  | zero =>
    simp only [zero_add]
    rw [← TernaryGoldbach.sum_zmod_eq_sum_range]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ' (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have hper : ((m + q : ℕ) : ZMod q) = ((m + 0 : ℕ) : ZMod q) := by
      push_cast; simp
    rw [ih, zero_add, hper] at h1
    have e : ∀ k, ((m + (k + 1) : ℕ) : ZMod q) = ((m + 1 + k : ℕ) : ZMod q) := fun k => by
      congr 1; ring
    simp only [e] at h2
    rw [h1] at h2
    linear_combination -h2

theorem sum_range_mul_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range (q * a), χ (k : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show q * (a + 1) = q * a + q by ring, Finset.sum_range_add, ih, zero_add]
    exact sum_range_shift_eq_zero hχ (q * a)

theorem norm_sum_range_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k : ZMod q)‖ ≤ q := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [Finset.sum_range_add, sum_range_mul_eq_zero hχ, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (n % q), ‖χ ((q * (n / q) + i : ℕ) : ZMod q)‖
      ≤ ∑ i ∈ range (n % q), (1 : ℝ) := Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one _ _
    _ = (n % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne q))).le

/-- The partial sums `S(n) = Σ_{1 ≤ k ≤ n} χ(k)`. -/
noncomputable def psum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ (k : ZMod q)

theorem norm_psum_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) : ‖psum χ n‖ ≤ q + 1 := by
  have h : ∑ k ∈ range (n + 1), χ (k : ZMod q) = χ (0 : ℕ) + psum χ n := by
    rw [Finset.sum_range_succ', add_comm, psum]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => χ (k : ZMod q)), zero_add,
      Finset.Ico_add_one_right_eq_Icc]
  have h2 : psum χ n = ∑ k ∈ range (n + 1), χ (k : ZMod q) - χ (0 : ℕ) := by rw [h]; ring
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sum_range_le hχ _) ?_)
  exact DirichletCharacter.norm_le_one _ _

omit [NeZero q] in
theorem measurable_psum_floor (χ : DirichletCharacter ℂ q) :
    Measurable fun t : ℝ => psum χ ⌊t⌋₊ :=
  (measurable_from_nat (f := psum χ)).comp Nat.measurable_floor

/-! ## `L(s, χ) = s ∫₁^∞ S(t) t^{-s-1} dt` for `ℜs > 0` -/

/-- `∫₁^∞ S(t) t^{-s-1} dt`. -/
noncomputable def Iint (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

omit [NeZero q] in
theorem aesm_integrand (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  refine (measurable_psum_floor χ).aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_integrand {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    ((q : ℝ) + 1)).mono' (aesm_integrand χ s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt (Iint χ) (∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s₀ + 1)) *
      (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_integrand χ s)
    (integrableOn_integrand hχ hs)
    ((aesm_integrand χ s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖psum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ ((q : ℝ) + 1) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_psum_le hχ _) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (psum χ ⌊t⌋₊)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

theorem differentiableOn_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s => s * Iint χ s) {s : ℂ | 0 < s.re} := fun _s hs =>
  (differentiableAt_id.mul (hasDerivAt_Iint hχ hs).differentiableAt).differentiableWithinAt

theorem LFunction_eq_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * Iint χ s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s * Iint χ s) U :=
    (differentiableOn_mul_Iint hχ).analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : χ.LFunction =ᶠ[nhds (2 : ℂ)] fun s => s * Iint χ s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound ((q : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact norm_psum_le hχ n
    exact LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs1) hO
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

/-- **`|L(s, χ)| ≤ (q + 1)|s|/ℜs`** for `ℜs > 0`, `χ ≠ 1`. -/
theorem norm_LFunction_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_Iint hχ hs, norm_mul, Iint]
  have hb : ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤ ((q : ℝ) + 1) / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
      ((q : ℝ) + 1)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
      have : s.re ≠ 0 := hs.ne'
      field_simp
      ring_nf
      field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (((q : ℝ) + 1) / s.re) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

end TernaryGoldbach.Explicit



/-!
# Growth of `L(s, χ)` for `ℜs ≤ 1/4` (`χ` primitive, `≠ 1`)

From the functional equation `Λ(1 − s, χ) = q^{s−1/2} ε Λ(s, χ⁻¹)`, `Λ(s, χ) = Γℝ(s + κ) L(s, χ)`:
`|L(1 − s, χ)| = q^{σ−1/2} π^{1/2−σ} |Γ((s+κ)/2)| / |Γ((1−s+κ)/2)| · |L(s, χ⁻¹)|`. The numerator is at
most `Γ(ℜ)` (the Gamma integral), and the reflection formula bounds the denominator below by
`π e^{−π|t|/2}/24`. The resulting bound grows like `e^{π|t|/2}`, which is all that is needed.
-/

open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

/-- `|Γ(w)| ≥ π e^{−π|ℑw|}/24` for `−4 ≤ ℜw ≤ 5/8`, `ℑw ≠ 0`. -/
theorem norm_Gamma_ge {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) (him : w.im ≠ 0) :
    π * Real.exp (-(π * |w.im|)) / 24 ≤ ‖Complex.Gamma w‖ := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_re, Complex.intCast_im, mul_zero] at this
    exact him ((mul_eq_zero.1 this).resolve_left Real.pi_ne_zero)
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hprod : ‖Complex.Gamma w‖ * ‖Complex.Gamma (1 - w)‖ = π / ‖Complex.sin (π * w)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs0 : 0 < ‖Complex.sin (π * w)‖ := norm_pos_iff.2 hsin
  have hG1pos : 0 < ‖Complex.Gamma (1 - w)‖ := by
    rcases (norm_nonneg (Complex.Gamma (1 - w))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      exact absurd hprod.symm (div_ne_zero Real.pi_ne_zero hs0.ne')
  have e1 : ‖Complex.Gamma w‖ = π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) := by
    rw [div_mul_eq_div_div, ← hprod]; field_simp
  rw [e1]
  have hden : ‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖ ≤ 24 * Real.exp (π * |w.im|) := by
    have := mul_le_mul hsinb hG1 hG1pos.le (Real.exp_pos _).le
    linarith
  calc π * Real.exp (-(π * |w.im|)) / 24 = π / (24 * Real.exp (π * |w.im|)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden

/-! ## The gamma factors -/

theorem norm_cpow_pi (s : ℂ) : ‖(π : ℂ) ^ s‖ = π ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]

/-- `|Γℝ(s)| ≤ 24` for `3/4 ≤ ℜs ≤ 9`... and for `ℜs + 1` in the same range. -/
theorem norm_Gammaℝ_le {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 10) : ‖Gammaℝ s‖ ≤ 24 := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s / 2).re = s.re / 2 := by simp
  have hpi : π ^ (-s / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hG : ‖Complex.Gamma (s / 2)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans (Gamma_le_24 (by rw [hre]; linarith)
      (by rw [hre]; linarith))
  calc π ^ (-s / 2).re * ‖Complex.Gamma (s / 2)‖ ≤ 1 * 24 :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ = 24 := by ring

/-- `|Γℝ(w)| ≥ 0.0628 e^{−π|ℑw|/2}` for `−8 ≤ ℜw ≤ 5/4`, `ℑw ≠ 0`. -/
theorem norm_Gammaℝ_ge {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) (him : w.im ≠ 0) :
    0.0628 * Real.exp (-(π * |w.im| / 2)) ≤ ‖Gammaℝ w‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_Gamma_ge (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him2]; exact div_ne_zero him two_ne_zero)
  rw [him2, abs_div, abs_two] at hG
  have hpi : 0.48 ≤ π ^ (-w / 2).re := by
    have he : (-w / 2).re = -(w.re / 2) := by simp; ring
    rw [he]
    have : π ^ (-(5 / 8 : ℝ)) ≤ π ^ (-(w.re / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine le_trans ?_ this
    rw [Real.rpow_neg Real.pi_pos.le, le_inv_comm₀ (by norm_num) (by positivity)]
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc 0.0628 * Real.exp (-(π * (|w.im| / 2)))
      ≤ 0.48 * (π * Real.exp (-(π * (|w.im| / 2))) / 24) := by
        have := Real.exp_pos (-(π * (|w.im| / 2)))
        nlinarith
    _ ≤ π ^ (-w / 2).re * ‖Complex.Gamma (w / 2)‖ :=
        mul_le_mul hpi hG (by positivity) (by positivity)

/-- `|1/Γ(w)| ≤ (24/π) e^{π|ℑw|}` for `−4 ≤ ℜw ≤ 5/8` (reflection; also at the poles). -/
theorem norm_inv_Gamma_le {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 24 / π * Real.exp (π * |w.im|) := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ ≤ 24 * Real.exp (π * |w.im|) :=
        mul_le_mul hG1 hsinb (norm_nonneg _) (by norm_num)
    _ = 24 / π * Real.exp (π * |w.im|) * π := by field_simp

/-- `|1/Γℝ(w)| ≤ 16 e^{π|ℑw|/2}` for `−8 ≤ ℜw ≤ 5/4`. -/
theorem norm_inv_Gammaℝ_le {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    ‖(Gammaℝ w)⁻¹‖ ≤ 16 * Real.exp (π * |w.im| / 2) := by
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_inv_Gamma_le (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him2, abs_div, abs_two] at hG
  have hpi : π ^ (-(-w / 2)).re ≤ 0.48⁻¹ := by
    have he : (-(-w / 2)).re = w.re / 2 := by simp; ring
    rw [he]
    have : π ^ (w.re / 2) ≤ π ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine this.trans ?_
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc π ^ (-(-w / 2)).re * ‖(Complex.Gamma (w / 2))⁻¹‖
      ≤ 0.48⁻¹ * (24 / π * Real.exp (π * (|w.im| / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 16 * Real.exp (π * (|w.im| / 2)) := by
        have hE := Real.exp_pos (π * (|w.im| / 2))
        have : 0.48⁻¹ * (24 / π) ≤ 16 := by
          rw [show (0.48⁻¹ : ℝ) * (24 / π) = 50 / π by norm_num; ring, div_le_iff₀ Real.pi_pos]
          linarith
        nlinarith

/-! ## The bound -/

theorem norm_rootNumber {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = √N := by
    rw [← TernaryGoldbach.norm_sq_gaussSum_of_isPrimitive hχ, Real.sqrt_sq (norm_nonneg _)]
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hg, norm_pow, Complex.norm_I, one_pow,
    div_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [this, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 hN).ne']

/-- **Growth on the left**: for `χ` primitive, `χ ≠ 1`, `−8 ≤ ℜz ≤ 1/4`:
`|L(z, χ)| ≤ 512 q⁹ (q + 1)(|ℑz| + 9) e^{π|ℑz|/2}`. -/
theorem norm_LFunction_left {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      Real.exp (π * |z.im| / 2) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact norm_Gammaℝ_le hσ1 (by linarith)
    · rw [ho.gammaFactor_def]; exact norm_Gammaℝ_le (by simp; linarith) (by simp; linarith)
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤ 16 * Real.exp (π * |z.im| / 2) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le (w := z + 1) (by simp; linarith) (by simp; linarith)
      simpa using this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ |z.im| + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * (24 * (((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4))) *
          (16 * Real.exp (π * |z.im| / 2)) := by
        gcongr
    _ = 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) * Real.exp (π * |z.im| / 2) := by ring

end TernaryGoldbach.Explicit


