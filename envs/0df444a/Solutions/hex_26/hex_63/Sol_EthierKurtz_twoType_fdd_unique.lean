-- Prove2me | solution 1 for EthierKurtz.twoType_fdd_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:43:59.307258+00:00
-- url     : https://prove2.me/submissions/6cb91fbb-8648-40ab-9d6b-e686b8e2c54a

import Mathlib
import Definitions.hex_02.hex_47.Def_EthierKurtz_IsTwoTypeBranching

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

open EthierKurtz

/-!
Uniqueness of finite-dimensional distributions for the two-type branching martingale problem,
via probability-generating-function duality.

* `mart_ext`: the martingale identity extends from finitely supported `f` to `f` dominated by
  `q^{z₁} q^{z₂}` (`q < 1`), by truncation and dominated convergence.
* `ode_exists`: the backward ODE `S_r' = rate_r (φ_r(S) - S_r)` has a solution staying in
  `[0, q]²` (solved in the variables `e^{rate_r τ} S_r` with Picard–Lindelöf).
* `duality`: `E[s^{Z_t} H] = E[S(t - s₀)^{Z_{s₀}} H]` for histories `H` up to time `s₀`.
* `good_all`: equality of PGFs on `(0,1)²` gives equality for all bounded test functions.
* `claim`: induction over sorted times; `solution` concludes by `Measure.ext_of_singleton`.
-/

namespace K1TT

noncomputable def pw (x : ℝ × ℝ) (z : ℕ × ℕ) : ℝ := x.1 ^ z.1 * x.2 ^ z.2

noncomputable def clamp01 (a : ℝ) : ℝ := max 0 (min a 1)

noncomputable def phic (ρ : Measure (ℕ × ℕ)) (x : ℝ × ℝ) : ℝ :=
  ∫ k, (clamp01 x.1) ^ k.1 * (clamp01 x.2) ^ k.2 ∂ρ

noncomputable def Gs (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) (x : ℝ × ℝ)
    (z : ℕ × ℕ) : ℝ :=
  rate 0 * z.1 * (x.1 ^ (z.1 - 1) * x.2 ^ z.2) * (phic (ρ 0) x - x.1) +
  rate 1 * z.2 * (x.1 ^ z.1 * x.2 ^ (z.2 - 1)) * (phic (ρ 1) x - x.2)

lemma clamp01_nonneg (a : ℝ) : 0 ≤ clamp01 a := le_max_left _ _
lemma clamp01_le_one (a : ℝ) : clamp01 a ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma clamp01_of_mem {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : clamp01 a = a := by
  unfold clamp01; rw [min_eq_left h1, max_eq_right h0]
lemma clamp01_lip (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  unfold clamp01
  rw [max_comm 0, max_comm 0]
  have h1 := abs_max_sub_max_le_abs (min a 1) (min b 1) 0
  have h2 := abs_min_sub_min_le_max a 1 b 1
  simp at h2
  linarith
lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

lemma nq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (n : ℝ) * q ^ (n - 1) ≤ 1 / (1 - q) := by
  have h1 : (n : ℝ) * q ^ (n - 1) ≤ ∑ j ∈ Finset.range n, q ^ j := by
    have : ∑ j ∈ Finset.range n, q ^ (n - 1) ≤ ∑ j ∈ Finset.range n, q ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_of_le_one hq0 hq1.le (by simp at hj; omega)
    simpa using this
  have h2 : ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne n]
    have hpos : 0 < 1 - q := by linarith
    have e : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) hpos.le
  linarith

lemma pw_bound {x : ℝ × ℝ} {q : ℝ} (h1 : 0 ≤ x.1) (h1' : x.1 ≤ q) (h2 : 0 ≤ x.2) (h2' : x.2 ≤ q)
    (z : ℕ × ℕ) : |pw x z| ≤ q ^ z.1 * q ^ z.2 := by
  unfold pw
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ h1 h1' _) (pow_le_pow_left₀ h2 h2' _) (by positivity)
    (pow_nonneg (h1.trans h1') _)

lemma gen_bound (rate : Fin 2 → ℝ) (hr : ∀ i, 0 ≤ rate i) (ρ : Fin 2 → Measure (ℕ × ℕ))
    [∀ i, IsProbabilityMeasure (ρ i)] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (f : ℕ × ℕ → ℝ) (hf : ∀ z, |f z| ≤ q ^ z.1 * q ^ z.2) (z : ℕ × ℕ) :
    |twoTypeGenerator rate ρ f z| ≤ 2 * (rate 0 + rate 1) / (1 - q) := by
  have hq1' : q ≤ 1 := hq1.le
  have hqa : ∀ a b : ℕ, q ^ a * q ^ b ≤ q ^ a := fun a b =>
    mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1')
  have hqb : ∀ a b : ℕ, q ^ a * q ^ b ≤ q ^ b := fun a b =>
    mul_le_of_le_one_left (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1')
  have T0 : |∫ k, f (z.1 - 1 + k.1, z.2 + k.2) - f z ∂ρ 0| ≤ 2 * q ^ (z.1 - 1) := by
    have := norm_integral_le_of_norm_le_const (μ := ρ 0)
      (f := fun k : ℕ × ℕ => f (z.1 - 1 + k.1, z.2 + k.2) - f z) (C := 2 * q ^ (z.1 - 1))
      (Filter.Eventually.of_forall fun k => by
        simp only [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        have e1 := (hf (z.1 - 1 + k.1, z.2 + k.2)).trans (hqa _ _)
        have e2 := (hf z).trans (hqa _ _)
        have e3 : q ^ (z.1 - 1 + k.1) ≤ q ^ (z.1 - 1) := pow_le_pow_of_le_one hq0 hq1' (by omega)
        have e4 : q ^ z.1 ≤ q ^ (z.1 - 1) := pow_le_pow_of_le_one hq0 hq1' (by omega)
        simp only at e1
        linarith)
    simpa using this
  have T1 : |∫ k, f (z.1 + k.1, z.2 - 1 + k.2) - f z ∂ρ 1| ≤ 2 * q ^ (z.2 - 1) := by
    have := norm_integral_le_of_norm_le_const (μ := ρ 1)
      (f := fun k : ℕ × ℕ => f (z.1 + k.1, z.2 - 1 + k.2) - f z) (C := 2 * q ^ (z.2 - 1))
      (Filter.Eventually.of_forall fun k => by
        simp only [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        have e1 := (hf (z.1 + k.1, z.2 - 1 + k.2)).trans (hqb _ _)
        have e2 := (hf z).trans (hqb _ _)
        have e3 : q ^ (z.2 - 1 + k.2) ≤ q ^ (z.2 - 1) := pow_le_pow_of_le_one hq0 hq1' (by omega)
        have e4 : q ^ z.2 ≤ q ^ (z.2 - 1) := pow_le_pow_of_le_one hq0 hq1' (by omega)
        simp only at e1
        linarith)
    simpa using this
  have n0 := nq_le hq0 hq1 z.1
  have n1 := nq_le hq0 hq1 z.2
  have hpos : 0 < 1 - q := by linarith
  unfold twoTypeGenerator
  have A : |rate 0 * z.1 * (∫ k, f (z.1 - 1 + k.1, z.2 + k.2) - f z ∂ρ 0)|
      ≤ 2 * rate 0 / (1 - q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hr 0), Nat.abs_cast]
    calc rate 0 * z.1 * |∫ k, f (z.1 - 1 + k.1, z.2 + k.2) - f z ∂ρ 0|
        ≤ rate 0 * z.1 * (2 * q ^ (z.1 - 1)) := by gcongr; exact mul_nonneg (hr 0) (Nat.cast_nonneg _)
      _ = 2 * rate 0 * (z.1 * q ^ (z.1 - 1)) := by ring
      _ ≤ 2 * rate 0 * (1 / (1 - q)) := by gcongr; linarith [hr 0]
      _ = 2 * rate 0 / (1 - q) := by ring
  have B : |rate 1 * z.2 * (∫ k, f (z.1 + k.1, z.2 - 1 + k.2) - f z ∂ρ 1)|
      ≤ 2 * rate 1 / (1 - q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hr 1), Nat.abs_cast]
    calc rate 1 * z.2 * |∫ k, f (z.1 + k.1, z.2 - 1 + k.2) - f z ∂ρ 1|
        ≤ rate 1 * z.2 * (2 * q ^ (z.2 - 1)) := by gcongr; exact mul_nonneg (hr 1) (Nat.cast_nonneg _)
      _ = 2 * rate 1 * (z.2 * q ^ (z.2 - 1)) := by ring
      _ ≤ 2 * rate 1 * (1 / (1 - q)) := by gcongr; linarith [hr 1]
      _ = 2 * rate 1 / (1 - q) := by ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * rate 0 / (1 - q) + 2 * rate 1 / (1 - q) := add_le_add A B
    _ = _ := by ring


lemma integrable_pow2 (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Integrable (fun k : ℕ × ℕ => a ^ k.1 * b ^ k.2) μ := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_one₀ (pow_le_one₀ ha ha') (by positivity) (pow_le_one₀ hb hb')

lemma phic_nonneg (μ : Measure (ℕ × ℕ)) (x : ℝ × ℝ) : 0 ≤ phic μ x :=
  integral_nonneg fun _ => mul_nonneg (pow_nonneg (clamp01_nonneg _) _)
    (pow_nonneg (clamp01_nonneg _) _)

lemma phic_le_one (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] (x : ℝ × ℝ) :
    phic μ x ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun k : ℕ × ℕ => (clamp01 x.1) ^ k.1 * (clamp01 x.2) ^ k.2) (C := 1)
    (ae_of_all _ fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (clamp01_nonneg _) _)
        (pow_nonneg (clamp01_nonneg _) _))]
      exact mul_le_one₀ (pow_le_one₀ (clamp01_nonneg _) (clamp01_le_one _))
        (pow_nonneg (clamp01_nonneg _) _) (pow_le_one₀ (clamp01_nonneg _) (clamp01_le_one _)))
  simp at this
  exact (le_abs_self _).trans (by simpa [phic] using this)

lemma phic_of_mem (μ : Measure (ℕ × ℕ)) {x : ℝ × ℝ} (h1 : 0 ≤ x.1) (h1' : x.1 ≤ 1)
    (h2 : 0 ≤ x.2) (h2' : x.2 ≤ 1) :
    phic μ x = ∫ k, x.1 ^ k.1 * x.2 ^ k.2 ∂μ := by
  simp [phic, clamp01_of_mem h1 h1', clamp01_of_mem h2 h2']

lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * |a - b| := by
  have := abs_pow_sub_pow_le a b n
  have hm : max |a| |b| ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (abs_nonneg _))
      (max_le (by rw [abs_of_nonneg ha]; exact ha') (by rw [abs_of_nonneg hb]; exact hb'))
  calc _ ≤ |a - b| * n * max |a| |b| ^ (n - 1) := this
    _ ≤ |a - b| * n * 1 := by gcongr
    _ = _ := by ring

lemma pow2_sub_le {a b c d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) (m n : ℕ) :
    |a ^ m * c ^ n - b ^ m * d ^ n| ≤ m * |a - b| + n * |c - d| := by
  have e : a ^ m * c ^ n - b ^ m * d ^ n = (a ^ m - b ^ m) * c ^ n + b ^ m * (c ^ n - d ^ n) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hc _), abs_of_nonneg (pow_nonneg hb _)]
  have h1 := pow_sub_pow_le ha ha' hb hb' m
  have h2 := pow_sub_pow_le hc hc' hd hd' n
  have h3 : c ^ n ≤ 1 := pow_le_one₀ hc hc'
  have h4 : b ^ m ≤ 1 := pow_le_one₀ hb hb'
  have h5 := abs_nonneg (a ^ m - b ^ m)
  have h6 := abs_nonneg (c ^ n - d ^ n)
  nlinarith [pow_nonneg hc n, pow_nonneg hb m]

lemma phic_lip (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ]
    (hm : Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) μ ∧ Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) μ)
    (x y : ℝ × ℝ) :
    |phic μ x - phic μ y| ≤ ((∫ k, (k.1 : ℝ) ∂μ) + ∫ k, (k.2 : ℝ) ∂μ) * dist x y := by
  set a := clamp01 x.1; set b := clamp01 y.1; set c := clamp01 x.2; set d := clamp01 y.2
  have ha := clamp01_nonneg x.1; have ha' := clamp01_le_one x.1
  have hb := clamp01_nonneg y.1; have hb' := clamp01_le_one y.1
  have hc := clamp01_nonneg x.2; have hc' := clamp01_le_one x.2
  have hd := clamp01_nonneg y.2; have hd' := clamp01_le_one y.2
  unfold phic
  rw [← integral_sub (integrable_pow2 μ ha ha' hc hc') (integrable_pow2 μ hb hb' hd hd')]
  have key : |∫ k, (a ^ k.1 * c ^ k.2 - b ^ k.1 * d ^ k.2) ∂μ|
      ≤ ∫ k, ((k.1 : ℝ) * |a - b| + (k.2 : ℝ) * |c - d|) ∂μ := by
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ ?_)
    · exact ((integrable_pow2 μ ha ha' hc hc').sub (integrable_pow2 μ hb hb' hd hd')).abs
    · exact (hm.1.mul_const _).add (hm.2.mul_const _)
    · intro k; exact pow2_sub_le ha ha' hb hb' hc hc' hd hd' k.1 k.2
  rw [integral_add (hm.1.mul_const _) (hm.2.mul_const _), integral_mul_const,
    integral_mul_const] at key
  refine key.trans ?_
  have m1 : 0 ≤ ∫ k, (k.1 : ℝ) ∂μ := integral_nonneg fun k => Nat.cast_nonneg _
  have m2 : 0 ≤ ∫ k, (k.2 : ℝ) ∂μ := integral_nonneg fun k => Nat.cast_nonneg _
  have d1 : |a - b| ≤ dist x y :=
    (clamp01_lip _ _).trans (by rw [← Real.dist_eq]; rw [Prod.dist_eq]; exact le_max_left _ _)
  have d2 : |c - d| ≤ dist x y :=
    (clamp01_lip _ _).trans (by rw [← Real.dist_eq]; rw [Prod.dist_eq]; exact le_max_right _ _)
  nlinarith

lemma continuous_phic (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ]
    (hm : Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) μ ∧ Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) μ) :
    Continuous (phic μ) := by
  have : LipschitzWith (⟨(∫ k, (k.1 : ℝ) ∂μ) + ∫ k, (k.2 : ℝ) ∂μ,
      add_nonneg (integral_nonneg fun k => Nat.cast_nonneg _)
        (integral_nonneg fun k => Nat.cast_nonneg _)⟩) (phic μ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq]; exact phic_lip μ hm x y
  exact this.continuous

lemma G_pw (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    {x : ℝ × ℝ} (h1 : 0 ≤ x.1) (h1' : x.1 ≤ 1) (h2 : 0 ≤ x.2) (h2' : x.2 ≤ 1) (z : ℕ × ℕ) :
    twoTypeGenerator rate ρ (pw x) z = Gs rate ρ x z := by
  obtain ⟨z1, z2⟩ := z
  unfold twoTypeGenerator Gs
  rw [phic_of_mem _ h1 h1' h2 h2', phic_of_mem _ h1 h1' h2 h2']
  congr 1
  · rcases z1 with _ | m
    · simp
    · simp only [pw, Nat.add_sub_cancel]
      have e : ∀ k : ℕ × ℕ, x.1 ^ (m + k.1) * x.2 ^ (z2 + k.2) - x.1 ^ (m + 1) * x.2 ^ z2
          = (x.1 ^ m * x.2 ^ z2) * (x.1 ^ k.1 * x.2 ^ k.2) - x.1 ^ (m + 1) * x.2 ^ z2 := by
        intro k; ring
      simp_rw [e]
      rw [integral_sub ((integrable_pow2 _ h1 h1' h2 h2').const_mul _) (integrable_const _),
        integral_const_mul, integral_const]
      simp; ring
  · rcases z2 with _ | m
    · simp
    · simp only [pw, Nat.add_sub_cancel]
      have e : ∀ k : ℕ × ℕ, x.1 ^ (z1 + k.1) * x.2 ^ (m + k.2) - x.1 ^ z1 * x.2 ^ (m + 1)
          = (x.1 ^ z1 * x.2 ^ m) * (x.1 ^ k.1 * x.2 ^ k.2) - x.1 ^ z1 * x.2 ^ (m + 1) := by
        intro k; ring
      simp_rw [e]
      rw [integral_sub ((integrable_pow2 _ h1 h1' h2 h2').const_mul _) (integrable_const _),
        integral_const_mul, integral_const]
      simp; ring

end K1TT

open Set

namespace K1TT

/-- the time-dependent field in the variables `Y_r = e^{rate_r τ} S_r`. -/
noncomputable def fY (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) (τ : ℝ) (y : ℝ × ℝ) :
    ℝ × ℝ :=
  (rate 0 * Real.exp (rate 0 * τ) *
      phic (ρ 0) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2),
    rate 1 * Real.exp (rate 1 * τ) *
      phic (ρ 1) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2))

lemma fY_comp_le (rate : Fin 2 → ℝ) (hr : ∀ i, 0 < rate i) (ρ : Fin 2 → Measure (ℕ × ℕ))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (i : Fin 2) {T τ : ℝ} (hτ : τ ∈ Icc 0 T) (y y' : ℝ × ℝ) :
    |rate i * Real.exp (rate i * τ) *
        phic (ρ i) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2) -
      rate i * Real.exp (rate i * τ) *
        phic (ρ i) (Real.exp (-(rate 0 * τ)) * y'.1, Real.exp (-(rate 1 * τ)) * y'.2)|
      ≤ rate i * Real.exp (rate i * T) * ((∫ k, (k.1 : ℝ) ∂ρ i) + ∫ k, (k.2 : ℝ) ∂ρ i) *
        dist y y' := by
  have hl := phic_lip (ρ i) (hmean i) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2)
    (Real.exp (-(rate 0 * τ)) * y'.1, Real.exp (-(rate 1 * τ)) * y'.2)
  have hd : dist (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2)
      (Real.exp (-(rate 0 * τ)) * y'.1, Real.exp (-(rate 1 * τ)) * y'.2) ≤ dist y y' := by
    rw [Prod.dist_eq, Prod.dist_eq]
    have e0 : Real.exp (-(rate 0 * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hr 0, hτ.1])
    have e1 : Real.exp (-(rate 1 * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hr 1, hτ.1])
    apply max_le_max
    · simp only [Real.dist_eq]
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) e0
    · simp only [Real.dist_eq]
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) e1
  have hM : 0 ≤ (∫ k, (k.1 : ℝ) ∂ρ i) + ∫ k, (k.2 : ℝ) ∂ρ i :=
    add_nonneg (integral_nonneg fun k => Nat.cast_nonneg _) (integral_nonneg fun k => Nat.cast_nonneg _)
  have hE : Real.exp (rate i * τ) ≤ Real.exp (rate i * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 (hr i).le)
  rw [← mul_sub, abs_mul, abs_of_pos (mul_pos (hr i) (Real.exp_pos _))]
  calc rate i * Real.exp (rate i * τ) * |_ - _|
      ≤ rate i * Real.exp (rate i * τ) * (((∫ k, (k.1 : ℝ) ∂ρ i) + ∫ k, (k.2 : ℝ) ∂ρ i) * dist y y') := by
        gcongr
        · exact (mul_pos (hr i) (Real.exp_pos _)).le
        · exact hl.trans (mul_le_mul_of_nonneg_left hd hM)
    _ ≤ rate i * Real.exp (rate i * T) * (((∫ k, (k.1 : ℝ) ∂ρ i) + ∫ k, (k.2 : ℝ) ∂ρ i) * dist y y') := by
        have := mul_nonneg hM (dist_nonneg (x := y) (y := y'))
        gcongr
        exact (hr i).le
    _ = _ := by ring

lemma ode_exists (rate : Fin 2 → ℝ) (hr : ∀ i, 0 < rate i) (ρ : Fin 2 → Measure (ℕ × ℕ))
    [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (s : ℝ × ℝ) (hs1 : 0 ≤ s.1) (hs1' : s.1 < 1) (hs2 : 0 ≤ s.2) (hs2' : s.2 < 1)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ (S : ℝ → ℝ × ℝ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧ S 0 = s ∧ Continuous S ∧
      (∀ τ, 0 ≤ (S τ).1 ∧ (S τ).1 ≤ q ∧ 0 ≤ (S τ).2 ∧ (S τ).2 ≤ q) ∧
      ∀ τ ∈ Ioo 0 T,
        HasDerivAt (fun v => (S v).1) (rate 0 * (phic (ρ 0) (S τ) - (S τ).1)) τ ∧
        HasDerivAt (fun v => (S v).2) (rate 1 * (phic (ρ 1) (S τ) - (S τ).2)) τ := by
  set M0 := (∫ k, (k.1 : ℝ) ∂ρ 0) + ∫ k, (k.2 : ℝ) ∂ρ 0
  set M1 := (∫ k, (k.1 : ℝ) ∂ρ 1) + ∫ k, (k.2 : ℝ) ∂ρ 1
  have hM0 : 0 ≤ M0 :=
    add_nonneg (integral_nonneg fun k => Nat.cast_nonneg _) (integral_nonneg fun k => Nat.cast_nonneg _)
  have hM1 : 0 ≤ M1 :=
    add_nonneg (integral_nonneg fun k => Nat.cast_nonneg _) (integral_nonneg fun k => Nat.cast_nonneg _)
  set Lr : ℝ := rate 0 * Real.exp (rate 0 * T) + rate 1 * Real.exp (rate 1 * T)
  have hLr : 0 ≤ Lr := by
    have := hr 0; have := hr 1; positivity
  set Kr : ℝ := rate 0 * Real.exp (rate 0 * T) * M0 + rate 1 * Real.exp (rate 1 * T) * M1
  have hKr : 0 ≤ Kr := by
    have := hr 0; have := hr 1; positivity
  let L : ℝ≥0 := ⟨Lr, hLr⟩
  let K : ℝ≥0 := ⟨Kr, hKr⟩
  let a : ℝ≥0 := ⟨Lr * T, mul_nonneg hLr hT⟩
  have hc0 := continuous_phic (ρ 0) (hmean 0)
  have hc1 := continuous_phic (ρ 1) (hmean 1)
  have hPL : IsPicardLindelof (fY rate ρ) (tmin := 0) (tmax := T) ⟨0, ⟨le_rfl, hT⟩⟩ s a 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      refine (LipschitzWith.of_dist_le_mul fun y y' => ?_).lipschitzOnWith
      rw [Prod.dist_eq, show (K : ℝ) = Kr from rfl]
      simp only [fY, Real.dist_eq, Kr]
      have h0 := fY_comp_le rate hr ρ hmean 0 hτ y y'
      have h1 := fY_comp_le rate hr ρ hmean 1 hτ y y'
      have hd := dist_nonneg (x := y) (y := y')
      apply max_le
      · refine h0.trans ?_
        have : 0 ≤ rate 1 * Real.exp (rate 1 * T) * M1 * dist y y' := by
          have := hr 1; positivity
        nlinarith
      · refine h1.trans ?_
        have : 0 ≤ rate 0 * Real.exp (rate 0 * T) * M0 * dist y y' := by
          have := hr 0; positivity
        nlinarith
    · intro y _
      apply Continuous.continuousOn
      unfold fY
      fun_prop
    · intro τ hτ y _
      rw [Prod.norm_def, show (L : ℝ) = Lr from rfl]
      simp only [fY, Real.norm_eq_abs, Lr]
      have b0 : |rate 0 * Real.exp (rate 0 * τ) *
          phic (ρ 0) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2)|
          ≤ rate 0 * Real.exp (rate 0 * T) := by
        rw [abs_of_nonneg (mul_nonneg (mul_pos (hr 0) (Real.exp_pos _)).le (phic_nonneg _ _))]
        calc _ ≤ rate 0 * Real.exp (rate 0 * τ) * 1 := by
              gcongr
              · exact (mul_pos (hr 0) (Real.exp_pos _)).le
              · exact phic_le_one _ _
          _ ≤ _ := by
              rw [mul_one]; gcongr
              · exact (hr 0).le
              · exact (hr 0).le
              · exact hτ.2
      have b1 : |rate 1 * Real.exp (rate 1 * τ) *
          phic (ρ 1) (Real.exp (-(rate 0 * τ)) * y.1, Real.exp (-(rate 1 * τ)) * y.2)|
          ≤ rate 1 * Real.exp (rate 1 * T) := by
        rw [abs_of_nonneg (mul_nonneg (mul_pos (hr 1) (Real.exp_pos _)).le (phic_nonneg _ _))]
        calc _ ≤ rate 1 * Real.exp (rate 1 * τ) * 1 := by
              gcongr
              · exact (mul_pos (hr 1) (Real.exp_pos _)).le
              · exact phic_le_one _ _
          _ ≤ _ := by
              rw [mul_one]; gcongr
              · exact (hr 1).le
              · exact (hr 1).le
              · exact hτ.2
      have p0 : 0 ≤ rate 0 * Real.exp (rate 0 * T) := (mul_pos (hr 0) (Real.exp_pos _)).le
      have p1 : 0 ≤ rate 1 * Real.exp (rate 1 * T) := (mul_pos (hr 1) (Real.exp_pos _)).le
      apply max_le <;> linarith
    · show Lr * max (T - 0) (0 - 0) ≤ Lr * T - 0
      simp [max_eq_left hT]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hα0
  have hY1 : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun v => (α v).1) (fY rate ρ τ (α τ)).1 (Icc 0 T) τ := fun τ hτ =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := α τ)).comp_hasDerivWithinAt τ (hα τ hτ)
  have hY2 : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun v => (α v).2) (fY rate ρ τ (α τ)).2 (Icc 0 T) τ := fun τ hτ =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := α τ)).comp_hasDerivWithinAt τ (hα τ hτ)
  have hexp : ∀ (i : Fin 2) τ, HasDerivAt (fun v => Real.exp (rate i * v))
      (rate i * Real.exp (rate i * τ)) τ := by
    intro i τ
    have := ((hasDerivAt_id τ).const_mul (rate i)).exp
    simp only [id, mul_one] at this
    exact this.congr_deriv (mul_comm _ _)
  have mono : ∀ (i : Fin 2) (Y : ℝ → ℝ) (Y' : ℝ → ℝ),
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt Y (Y' τ) (Icc 0 T) τ) →
      (∀ τ ∈ Icc 0 T, 0 ≤ Y' τ ∧ Y' τ ≤ rate i * Real.exp (rate i * τ)) →
      ∀ τ ∈ Icc 0 T, Y 0 ≤ Y τ ∧ Y τ - Real.exp (rate i * τ) ≤ Y 0 - 1 := by
    intro i Y Y' hd hb τ hτ
    have hc : ContinuousOn Y (Icc 0 T) := fun v hv => (hd v hv).continuousWithinAt
    have m1 : MonotoneOn Y (Icc 0 T) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc (f' := Y')
      · intro v hv; rw [interior_Icc] at hv ⊢
        exact (hd v (Ioo_subset_Icc_self hv)).mono Ioo_subset_Icc_self
      · intro v hv; rw [interior_Icc] at hv; exact (hb v (Ioo_subset_Icc_self hv)).1
    have m2 : AntitoneOn (fun v => Y v - Real.exp (rate i * v)) (Icc 0 T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (hc.sub (by fun_prop)) (f' := fun v => Y' v - rate i * Real.exp (rate i * v))
      · intro v hv; rw [interior_Icc] at hv ⊢
        exact ((hd v (Ioo_subset_Icc_self hv)).mono Ioo_subset_Icc_self).sub
          (hexp i v).hasDerivWithinAt
      · intro v hv; rw [interior_Icc] at hv
        have := (hb v (Ioo_subset_Icc_self hv)).2; linarith
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    refine ⟨m1 h0 hτ hτ.1, ?_⟩
    have := m2 h0 hτ hτ.1
    simpa using this
  have b1 := mono 0 (fun v => (α v).1) _ hY1 (fun τ _ => by
    refine ⟨mul_nonneg (mul_pos (hr 0) (Real.exp_pos _)).le (phic_nonneg _ _), ?_⟩
    simp only [fY]
    have := phic_le_one (ρ 0) (Real.exp (-(rate 0 * τ)) * (α τ).1,
      Real.exp (-(rate 1 * τ)) * (α τ).2)
    have hp := (mul_pos (hr 0) (Real.exp_pos (rate 0 * τ)))
    nlinarith)
  have b2 := mono 1 (fun v => (α v).2) _ hY2 (fun τ _ => by
    refine ⟨mul_nonneg (mul_pos (hr 1) (Real.exp_pos _)).le (phic_nonneg _ _), ?_⟩
    simp only [fY]
    have := phic_le_one (ρ 1) (Real.exp (-(rate 0 * τ)) * (α τ).1,
      Real.exp (-(rate 1 * τ)) * (α τ).2)
    have hp := (mul_pos (hr 1) (Real.exp_pos (rate 1 * τ)))
    nlinarith)
  simp only [hα0] at b1 b2
  set Sraw : ℝ → ℝ × ℝ := fun v =>
    (Real.exp (-(rate 0 * v)) * (α v).1, Real.exp (-(rate 1 * v)) * (α v).2) with hSraw
  set q0 := 1 - (1 - s.1) * Real.exp (-(rate 0 * T))
  set q1 := 1 - (1 - s.2) * Real.exp (-(rate 1 * T))
  have hEE : ∀ (i : Fin 2) v, Real.exp (-(rate i * v)) * Real.exp (rate i * v) = 1 := by
    intro i v; rw [← Real.exp_add]; simp
  have bnd : ∀ (i : Fin 2) (si Y Yτ τ : ℝ), 0 ≤ si → si < 1 → τ ∈ Icc 0 T → si ≤ Yτ →
      Yτ - Real.exp (rate i * τ) ≤ si - 1 →
      0 ≤ Real.exp (-(rate i * τ)) * Yτ ∧
        Real.exp (-(rate i * τ)) * Yτ ≤ 1 - (1 - si) * Real.exp (-(rate i * T)) := by
    intro i si _ Yτ τ h0 h1 hτ hl hu
    have he := Real.exp_pos (-(rate i * τ))
    refine ⟨mul_nonneg he.le (h0.trans hl), ?_⟩
    have hET : Real.exp (-(rate i * T)) ≤ Real.exp (-(rate i * τ)) :=
      Real.exp_le_exp.2 (by nlinarith [hr i, hτ.2])
    have := hEE i τ
    calc Real.exp (-(rate i * τ)) * Yτ
        ≤ Real.exp (-(rate i * τ)) * (Real.exp (rate i * τ) + si - 1) := by gcongr; linarith
      _ = 1 - (1 - si) * Real.exp (-(rate i * τ)) := by rw [mul_sub, mul_add, this]; ring
      _ ≤ _ := by gcongr
  have hq0 : 0 ≤ q0 := by
    have : Real.exp (-(rate 0 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hr 0])
    nlinarith [Real.exp_pos (-(rate 0 * T))]
  have hq0' : q0 < 1 := by
    have := mul_pos (show 0 < 1 - s.1 by linarith) (Real.exp_pos (-(rate 0 * T))); linarith
  have hq1' : q1 < 1 := by
    have := mul_pos (show 0 < 1 - s.2 by linarith) (Real.exp_pos (-(rate 1 * T))); linarith
  have hSb : ∀ τ ∈ Icc 0 T, 0 ≤ (Sraw τ).1 ∧ (Sraw τ).1 ≤ max q0 q1 ∧
      0 ≤ (Sraw τ).2 ∧ (Sraw τ).2 ≤ max q0 q1 := by
    intro τ hτ
    have c1 := bnd 0 s.1 0 _ τ hs1 hs1' hτ (b1 τ hτ).1 (b1 τ hτ).2
    have c2 := bnd 1 s.2 0 _ τ hs2 hs2' hτ (b2 τ hτ).1 (b2 τ hτ).2
    exact ⟨c1.1, c1.2.trans (le_max_left _ _), c2.1, c2.2.trans (le_max_right _ _)⟩
  have hSd : ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun v => (Sraw v).1) (rate 0 * (phic (ρ 0) (Sraw τ) - (Sraw τ).1)) τ ∧
      HasDerivAt (fun v => (Sraw v).2) (rate 1 * (phic (ρ 1) (Sraw τ) - (Sraw τ).2)) τ := by
    intro τ hτ
    have hn := Icc_mem_nhds hτ.1 hτ.2
    have d1 := (hY1 τ (Ioo_subset_Icc_self hτ)).hasDerivAt hn
    have d2 := (hY2 τ (Ioo_subset_Icc_self hτ)).hasDerivAt hn
    have e1 := ((hasDerivAt_id τ).const_mul (rate 0)).neg.exp
    have e2 := ((hasDerivAt_id τ).const_mul (rate 1)).neg.exp
    have h1 := hEE 0 τ
    have h2 := hEE 1 τ
    constructor
    · refine (e1.mul d1).congr_deriv ?_
      simp only [hSraw, fY, id]
      linear_combination (rate 0 * phic (ρ 0) (Real.exp (-(rate 0 * τ)) * (α τ).1,
        Real.exp (-(rate 1 * τ)) * (α τ).2)) * h1
    · refine (e2.mul d2).congr_deriv ?_
      simp only [hSraw, fY, id]
      linear_combination (rate 1 * phic (ρ 1) (Real.exp (-(rate 0 * τ)) * (α τ).1,
        Real.exp (-(rate 1 * τ)) * (α τ).2)) * h2
  have hαc : ContinuousOn α (Icc 0 T) := fun v hv => (hα v hv).continuousWithinAt
  have hSc : ContinuousOn Sraw (Icc 0 T) := by
    apply ContinuousOn.prodMk
    · exact (by fun_prop : Continuous fun v => Real.exp (-(rate 0 * v))).continuousOn.mul
        (continuous_fst.comp_continuousOn hαc)
    · exact (by fun_prop : Continuous fun v => Real.exp (-(rate 1 * v))).continuousOn.mul
        (continuous_snd.comp_continuousOn hαc)
  refine ⟨fun τ => Sraw (projIcc 0 T hT τ), max q0 q1, hq0.trans (le_max_left _ _),
    max_lt hq0' hq1', ?_, ?_, ?_, ?_⟩
  · simp [hSraw, hα0]
  · exact hSc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun τ => (projIcc 0 T hT τ).2)
  · intro τ; exact hSb _ (projIcc 0 T hT τ).2
  · intro τ hτ
    have hn := Icc_mem_nhds hτ.1 hτ.2
    have hev : (fun v => Sraw (projIcc 0 T hT v)) =ᶠ[𝓝 τ] Sraw := by
      filter_upwards [hn] with v hv
      simp [projIcc_of_mem hT hv]
    have hτ' : Sraw (projIcc 0 T hT τ) = Sraw τ := by
      simp [projIcc_of_mem hT (Ioo_subset_Icc_self hτ)]
    beta_reduce
    rw [hτ']
    exact ⟨(hSd τ hτ).1.congr_of_eventuallyEq (hev.fun_comp Prod.fst),
      (hSd τ hτ).2.congr_of_eventuallyEq (hev.fun_comp Prod.snd)⟩

end K1TT

namespace K1TT

lemma meas_Zt {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℕ × ℕ}
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (t : ℝ≥0) : Measurable (Z t) :=
  hZm.comp (measurable_const.prodMk measurable_id)

lemma meas_Zu {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℕ × ℕ}
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => Z p.1.toNNReal p.2) :=
  hZm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

lemma hist_meas {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℕ × ℕ}
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → ℕ × ℕ → ℝ) : Measurable (fun w => ∏ i, h i (Z (r i) w)) :=
  Finset.measurable_prod _ fun i _ => (measurable_of_countable (h i)).comp (meas_Zt hZm (r i))

lemma hist_bdd {Ω : Type*} {Z : ℝ≥0 → Ω → ℕ × ℕ} {n : ℕ} (r : Fin n → ℝ≥0)
    (h : Fin n → ℕ × ℕ → ℝ) (hh : ∀ i, ∃ C : ℝ, ∀ x, |h i x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |∏ i, h i (Z (r i) w)| ≤ C := by
  choose C hC using hh
  refine ⟨∏ i, C i, Finset.prod_nonneg fun i _ => (abs_nonneg _).trans (hC i (0, 0)), fun w => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hC i _)

lemma integrable_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {F : Ω → ℝ} (hF : Measurable F) (C : ℝ) (hC : ∀ w, |F w| ≤ C) : Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact hC w)

/-- truncation -/
def ftr (f : ℕ × ℕ → ℝ) (K : ℕ) (z : ℕ × ℕ) : ℝ := if z.1 ≤ K ∧ z.2 ≤ K then f z else 0

lemma ftr_ev (f : ℕ × ℕ → ℝ) (z : ℕ × ℕ) : ∀ᶠ K in atTop, ftr f K z = f z := by
  filter_upwards [eventually_ge_atTop (max z.1 z.2)] with K hK
  simp [ftr, (le_max_left _ _).trans hK, (le_max_right _ _).trans hK]

lemma ftr_abs (f : ℕ × ℕ → ℝ) (K : ℕ) (z : ℕ × ℕ) : |ftr f K z| ≤ |f z| := by
  unfold ftr; split_ifs <;> simp

lemma ftr_supp (f : ℕ × ℕ → ℝ) (K : ℕ) : (Function.support (ftr f K)).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range (K + 1) ×ˢ Finset.range (K + 1)))
  intro z hz
  simp only [Function.mem_support, ftr, ne_eq, ite_eq_right_iff, not_forall] at hz
  obtain ⟨⟨h1, h2⟩, _⟩ := hz
  simp [h1, h2]

lemma tendsto_int_ev (μ : Measure (ℕ × ℕ)) [IsProbabilityMeasure μ] (g : ℕ → ℕ × ℕ → ℝ)
    (g0 : ℕ × ℕ → ℝ) (C : ℝ) (hb : ∀ K k, |g K k| ≤ C) (hl : ∀ k, ∀ᶠ K in atTop, g K k = g0 k) :
    Tendsto (fun K => ∫ k, g K k ∂μ) atTop (𝓝 (∫ k, g0 k ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun K => (measurable_of_countable _).aestronglyMeasurable) (integrable_const _)
    (fun K => ae_of_all _ fun k => by rw [Real.norm_eq_abs]; exact hb K k)
    (ae_of_all _ fun k => tendsto_const_nhds.congr' (by
      filter_upwards [hl k] with K hK; exact hK.symm))

lemma G_ftr_tendsto (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ))
    [∀ i, IsProbabilityMeasure (ρ i)] (f : ℕ × ℕ → ℝ) (hf : ∀ z, |f z| ≤ 1) (z : ℕ × ℕ) :
    Tendsto (fun K => twoTypeGenerator rate ρ (ftr f K) z) atTop
      (𝓝 (twoTypeGenerator rate ρ f z)) := by
  unfold twoTypeGenerator
  have hb : ∀ K x y, |ftr f K x - ftr f K y| ≤ 2 := fun K x y => by
    have := ftr_abs f K x; have := ftr_abs f K y; have := hf x; have := hf y
    have := abs_sub (ftr f K x) (ftr f K y); linarith
  refine Tendsto.add (Tendsto.const_mul _ ?_) (Tendsto.const_mul _ ?_)
  · refine tendsto_int_ev (ρ 0) _ _ 2 (fun K k => hb K _ _) (fun k => ?_)
    filter_upwards [ftr_ev f (z.1 - 1 + k.1, z.2 + k.2), ftr_ev f z] with K h1 h2
    rw [h1, h2]
  · refine tendsto_int_ev (ρ 1) _ _ 2 (fun K k => hb K _ _) (fun k => ?_)
    filter_upwards [ftr_ev f (z.1 + k.1, z.2 - 1 + k.2), ftr_ev f z] with K h1 h2
    rw [h1, h2]

section mart
variable {Ω : Type*} [MeasurableSpace Ω] (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ))
  [∀ i, IsProbabilityMeasure (ρ i)] (P : Measure Ω) [IsProbabilityMeasure P]
  (Z : ℝ≥0 → Ω → ℕ × ℕ)

omit [∀ i, IsProbabilityMeasure (ρ i)] in
/-- splitting the martingale identity, for bounded `f` with bounded generator. -/
lemma mart_split (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (f : ℕ × ℕ → ℝ) (Cf : ℝ) (hf : ∀ z, |f z| ≤ Cf) (CG : ℝ)
    (hG : ∀ z, |twoTypeGenerator rate ρ f z| ≤ CG) (s t : ℝ≥0) (hst : s ≤ t)
    (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hH : ∀ w, |H w| ≤ CH) :
    ∫ w, (f (Z t w) - f (Z s w) -
        ∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ f (Z u.toNNReal w)) * H w ∂P =
      (∫ w, f (Z t w) * H w ∂P) - (∫ w, f (Z s w) * H w ∂P) -
        ∫ u in (s : ℝ)..(t : ℝ), ∫ w, twoTypeGenerator rate ρ f (Z u.toNNReal w) * H w ∂P := by
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hf (0, 0))
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hG (0, 0))
  have hst' : (s : ℝ) ≤ t := hst
  set F : ℝ → Ω → ℝ := fun u w => twoTypeGenerator rate ρ f (Z u.toNNReal w) * H w with hFdef
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hFdef]
    exact ((measurable_of_countable (twoTypeGenerator rate ρ f)).comp (meas_Zu hZm)).mul
      (hHm.comp measurable_snd)
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (uIoc (s : ℝ) t)).prod P) := by
    rw [uIoc_of_le hst']
    refine integrable_bdd _ hFm (CG * CH) fun p => ?_
    simp only [Function.uncurry, hFdef, abs_mul]
    exact mul_le_mul (hG _) (hH _) (abs_nonneg _) hCG
  have i1 : ∀ t' : ℝ≥0, Integrable (fun w => f (Z t' w) * H w) P := fun t' =>
    integrable_bdd _ (((measurable_of_countable f).comp (meas_Zt hZm t')).mul hHm) (Cf * CH)
      fun w => by rw [abs_mul]; exact mul_le_mul (hf _) (hH _) (abs_nonneg _) hCf
  have i3 : Integrable (fun w => (∫ u in (s : ℝ)..(t : ℝ),
      twoTypeGenerator rate ρ f (Z u.toNNReal w)) * H w) P := by
    have := hFi.integral_prod_right
    rw [uIoc_of_le hst'] at this
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [Function.uncurry, hFdef]
    rw [intervalIntegral.integral_of_le hst', integral_mul_const]
  have e : ∀ w, (f (Z t w) - f (Z s w) -
        ∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ f (Z u.toNNReal w)) * H w =
      f (Z t w) * H w - f (Z s w) * H w -
        (∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ f (Z u.toNNReal w)) * H w := by
    intro w; ring
  simp_rw [e]
  rw [integral_sub (f := fun w => f (Z t w) * H w - f (Z s w) * H w) ((i1 t).sub (i1 s)) i3,
    integral_sub (i1 t) (i1 s)]
  congr 1
  rw [intervalIntegral_integral_swap hFi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hFdef]
  rw [intervalIntegral.integral_mul_const]

omit [∀ i, IsProbabilityMeasure (ρ i)] in
lemma meas_Gu (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (g : ℕ × ℕ → ℝ) (w : Ω) :
    Measurable (fun u : ℝ => g (Z u.toNNReal w)) :=
  (measurable_of_countable g).comp ((meas_Zu hZm).comp (measurable_id.prodMk measurable_const))

/-- the martingale identity extended to `f` dominated by `q^{z₁} q^{z₂}`. -/
lemma mart_ext (hr : ∀ i, 0 ≤ rate i) (hZ : IsTwoTypeBranching rate ρ P Z)
    (f : ℕ × ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hf : ∀ z, |f z| ≤ q ^ z.1 * q ^ z.2)
    (s t : ℝ≥0) (hst : s ≤ t) {n : ℕ} (r : Fin n → ℝ≥0) (hrs : ∀ i, r i ≤ s)
    (h : Fin n → ℕ × ℕ → ℝ) (hh : ∀ i, ∃ C : ℝ, ∀ x, |h i x| ≤ C) :
    (∫ w, f (Z t w) * ∏ i, h i (Z (r i) w) ∂P) - (∫ w, f (Z s w) * ∏ i, h i (Z (r i) w) ∂P) =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ w, twoTypeGenerator rate ρ f (Z u.toNNReal w) *
        ∏ i, h i (Z (r i) w) ∂P := by
  obtain ⟨hZm, -, hmart⟩ := hZ
  set H := fun w => ∏ i, h i (Z (r i) w) with hHdef
  have hHm : Measurable H := hist_meas hZm r h
  obtain ⟨CH, hCH0, hHb⟩ := hist_bdd (Z := Z) r h hh
  have hq1' : ∀ z : ℕ × ℕ, q ^ z.1 * q ^ z.2 ≤ 1 := fun z =>
    mul_le_one₀ (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le)
  have hf1 : ∀ z, |f z| ≤ 1 := fun z => (hf z).trans (hq1' z)
  have hfK : ∀ K z, |ftr f K z| ≤ q ^ z.1 * q ^ z.2 := fun K z => (ftr_abs f K z).trans (hf z)
  have hfK1 : ∀ K z, |ftr f K z| ≤ 1 := fun K z => (hfK K z).trans (hq1' z)
  set CG := 2 * (rate 0 + rate 1) / (1 - q)
  have hGK : ∀ K z, |twoTypeGenerator rate ρ (ftr f K) z| ≤ CG := fun K z =>
    gen_bound rate hr ρ hq0 hq1 _ (hfK K) z
  have hGf : ∀ z, |twoTypeGenerator rate ρ f z| ≤ CG := fun z => gen_bound rate hr ρ hq0 hq1 _ hf z
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGf (0, 0))
  have hst' : (s : ℝ) ≤ t := hst
  set D : ℕ → Ω → ℝ := fun K w => ftr f K (Z t w) - ftr f K (Z s w) -
    ∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ (ftr f K) (Z u.toNNReal w) with hDdef
  set D' : Ω → ℝ := fun w => f (Z t w) - f (Z s w) -
    ∫ u in (s : ℝ)..(t : ℝ), twoTypeGenerator rate ρ f (Z u.toNNReal w) with hD'def
  have hK : ∀ K, Integrable (D K) P ∧ ∫ w, D K w * H w ∂P = 0 := by
    intro K
    obtain ⟨hi, hz⟩ := hmart (ftr f K) (ftr_supp f K) s t hst
    exact ⟨hi, hz n r hrs h (fun i => ⟨measurable_of_countable _, hh i⟩)⟩
  have hlim : Tendsto (fun K => ∫ w, D K w * H w ∂P) atTop (𝓝 (∫ w, D' w * H w ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 + CG * (t - s)) * CH)
      (fun K => (hK K).1.aestronglyMeasurable.mul hHm.aestronglyMeasurable)
      (integrable_const _) (fun K => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (hHb w) (abs_nonneg _) (by positivity)
      have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
        (C := CG) (f := fun u => twoTypeGenerator rate ρ (ftr f K) (Z u.toNNReal w))
        (fun u _ => by rw [Real.norm_eq_abs]; exact hGK K _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst')] at i1
      have a1 := hfK1 K (Z t w); have a2 := hfK1 K (Z s w)
      simp only [hDdef]
      calc _ ≤ |ftr f K (Z t w) - ftr f K (Z s w)| + |∫ u in (s : ℝ)..(t : ℝ),
              twoTypeGenerator rate ρ (ftr f K) (Z u.toNNReal w)| := abs_sub _ _
        _ ≤ |ftr f K (Z t w)| + |ftr f K (Z s w)| + CG * (t - s) := by
              gcongr; exact abs_sub _ _
        _ ≤ _ := by linarith
    · refine Tendsto.mul_const _ (Tendsto.sub (Tendsto.sub ?_ ?_) ?_)
      · exact tendsto_const_nhds.congr' ((ftr_ev f (Z t w)).mono fun K h => h.symm)
      · exact tendsto_const_nhds.congr' ((ftr_ev f (Z s w)).mono fun K h => h.symm)
      · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => CG)
          (Eventually.of_forall fun K => (meas_Gu Z hZm _ w).aestronglyMeasurable)
          (Eventually.of_forall fun K => ae_of_all _ fun u _ => by
            rw [Real.norm_eq_abs]; exact hGK K _)
          intervalIntegrable_const (ae_of_all _ fun u _ => G_ftr_tendsto rate ρ f hf1 _)
  have hD0 : ∫ w, D' w * H w ∂P = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun K => (hK K).2.symm)
  rw [← sub_eq_zero, ← mart_split rate ρ P Z hZm f 1 hf1 CG hGf s t hst H hHm CH hHb]
  exact hD0

end mart

end K1TT

namespace K1TT

lemma chi_const (Φ Ψ : ℝ → ℝ → ℝ) (c b0 b1 B : ℝ) (hb : b0 ≤ b1)
    (hΨ : ∀ a b, |Ψ a b| ≤ B)
    (hi1 : ∀ a x y, IntervalIntegrable (Ψ a) volume x y)
    (hi2 : ∀ b x y, IntervalIntegrable (fun v => Ψ v b) volume x y)
    (h1 : ∀ a x y, b0 ≤ x → x ≤ y → y ≤ b1 → Φ a y - Φ a x = ∫ u in x..y, Ψ a u)
    (h2 : ∀ b ∈ Icc b0 b1, ∀ x y, c - b1 ≤ x → x ≤ y → y ≤ c - b0 →
      Φ y b - Φ x b = ∫ v in x..y, Ψ v b)
    (h4 : ∀ b ∈ Ico b0 b1, Tendsto (fun p : ℝ × ℝ => Ψ p.1 p.2) (𝓝 (c - b) ×ˢ 𝓝[≥] b)
      (𝓝 (Ψ (c - b) b))) :
    Φ (c - b1) b1 = Φ (c - b0) b0 := by
  set χ : ℝ → ℝ := fun b => Φ (c - b) b with hχ
  have hB : 0 ≤ B := (abs_nonneg _).trans (hΨ 0 0)
  have key : ∀ b b', b0 ≤ b → b ≤ b' → b' ≤ b1 →
      χ b' - χ b = (∫ u in b..b', Ψ (c - b') u) - ∫ v in (c - b')..(c - b), Ψ v b := by
    intro b b' hb0 hbb hb1
    have e1 := h1 (c - b') b b' hb0 hbb hb1
    have e2 := h2 b ⟨hb0, hbb.trans hb1⟩ (c - b') (c - b) (by linarith) (by linarith) (by linarith)
    simp only [hχ]
    linarith
  have lip : ∀ b b', b0 ≤ b → b ≤ b' → b' ≤ b1 → |χ b' - χ b| ≤ 2 * B * (b' - b) := by
    intro b b' hb0 hbb hb1
    rw [key b b' hb0 hbb hb1]
    have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b')
      (f := fun u => Ψ (c - b') u) (C := B) (fun u _ => by rw [Real.norm_eq_abs]; exact hΨ _ _)
    have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - b') (b := c - b)
      (f := fun v => Ψ v b) (C := B) (fun u _ => by rw [Real.norm_eq_abs]; exact hΨ _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ b' - b by linarith)] at i1
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ c - b - (c - b') by linarith)] at i2
    have := abs_sub (∫ u in b..b', Ψ (c - b') u) (∫ v in (c - b')..(c - b), Ψ v b)
    linarith
  have hcont : ContinuousOn χ (Icc b0 b1) := by
    have : LipschitzOnWith (Real.toNNReal (2 * B)) χ (Icc b0 b1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
      rcases le_total x y with hxy | hxy
      · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact lip x y hx.1 hxy hy.2
      · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
        exact lip y x hy.1 hxy hx.2
    exact this.continuousOn
  have hderiv : ∀ b ∈ Ico b0 b1, HasDerivWithinAt χ 0 (Ici b) b := by
    intro b hb
    rw [hasDerivWithinAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    set L := Ψ (c - b) b
    have hev := (Metric.tendsto_nhds.1 (h4 b hb)) (ε / 2) (by linarith)
    obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.1 hev
    obtain ⟨δ1, hδ1, hpa'⟩ := Metric.eventually_nhds_iff.1 hpa
    obtain ⟨δ2, hδ2, hpb'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpb)
    set δ := min (min δ1 δ2) (b1 - b)
    have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (by linarith [hb.2])
    filter_upwards [Ico_mem_nhdsGE (show b < b + δ by linarith)] with b' hb'
    have hδa : δ ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδb : δ ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδc : δ ≤ b1 - b := min_le_right _ _
    have hbb : b ≤ b' := hb'.1
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rw [key b b' hb.1 hbb (by linarith [hb'.2]), abs_of_nonneg (sub_nonneg.2 hbb)]
    have A : ∀ u ∈ uIoc b b', |Ψ (c - b') u - L| ≤ ε / 2 := by
      intro u hu
      rw [uIoc_of_le hbb] at hu
      have := hP (x := c - b') (y := u) (hpa' (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb'.2]))
        (hpb' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2, hb'.2])
          (show b ≤ u from hu.1.le))
      rw [Real.dist_eq] at this; exact this.le
    have Bv : ∀ v ∈ uIoc (c - b') (c - b), |Ψ v b - L| ≤ ε / 2 := by
      intro v hv
      rw [uIoc_of_le (by linarith)] at hv
      have := hP (x := v) (y := b) (hpa' (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2, hb'.2]))
        (hpb' (by simpa using hδ2) (le_refl b))
      rw [Real.dist_eq] at this; exact this.le
    have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b')
      (f := fun u => Ψ (c - b') u - L) (C := ε / 2) (fun u hu => by
        rw [Real.norm_eq_abs]; exact A u hu)
    have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - b') (b := c - b)
      (f := fun v => Ψ v b - L) (C := ε / 2) (fun v hv => by
        rw [Real.norm_eq_abs]; exact Bv v hv)
    rw [intervalIntegral.integral_sub (hi1 _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ b' - b by linarith)] at i1
    rw [intervalIntegral.integral_sub (hi2 _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, Real.norm_eq_abs,
      abs_of_nonneg (show (0:ℝ) ≤ c - b - (c - b') by linarith)] at i2
    simp only [smul_eq_mul] at i1 i2
    have e : c - b - (c - b') = b' - b := by ring
    rw [e] at i2
    set I1 := ∫ u in b..b', Ψ (c - b') u
    set I2 := ∫ v in (c - b')..(c - b), Ψ v b
    have : |I1 - I2| ≤ |I1 - (b' - b) * L| + |I2 - (b' - b) * L| := by
      have := abs_sub (I1 - (b' - b) * L) (I2 - (b' - b) * L)
      have e2 : I1 - (b' - b) * L - (I2 - (b' - b) * L) = I1 - I2 := by ring
      rw [e2] at this; exact this
    linarith
  have := constant_of_has_deriv_right_zero hcont hderiv b1 ⟨hb, le_rfl⟩
  simpa [hχ] using this

end K1TT

namespace K1TT

lemma ii_of_bdd (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (h : ∀ x, |g x| ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff, uIoc_eq_union]
  refine IntegrableOn.union ?_ ?_ <;>
  · exact integrable_bdd _ hg C h

lemma pw_cont (z : ℕ × ℕ) : Continuous (fun x : ℝ × ℝ => pw x z) := by
  unfold pw; fun_prop

lemma Gs_cont (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i)) (z : ℕ × ℕ) :
    Continuous (fun x : ℝ × ℝ => Gs rate ρ x z) := by
  have := continuous_phic (ρ 0) (hmean 0)
  have := continuous_phic (ρ 1) (hmean 1)
  unfold Gs; fun_prop

lemma abs_integral_le_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ) (C : ℝ) (h : ∀ w, |F w| ≤ C) : |∫ w, F w ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := F) (C := C)
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact h w)
  simpa using this

section dual
variable {Ω : Type*} [MeasurableSpace Ω] (rate : Fin 2 → ℝ) (ρ : Fin 2 → Measure (ℕ × ℕ))
  [∀ i, IsProbabilityMeasure (ρ i)] (P : Measure Ω) [IsProbabilityMeasure P]
  (Z : ℝ≥0 → Ω → ℕ × ℕ)

lemma duality (hr : ∀ i, 0 < rate i)
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (hZ : IsTwoTypeBranching rate ρ P Z)
    (S : ℝ → ℝ × ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hSc : Continuous S)
    (hSb : ∀ τ, 0 ≤ (S τ).1 ∧ (S τ).1 ≤ q ∧ 0 ≤ (S τ).2 ∧ (S τ).2 ≤ q)
    (s0 t : ℝ≥0) (hst : s0 ≤ t)
    (hSd : ∀ τ ∈ Ioo 0 ((t : ℝ) - s0),
        HasDerivAt (fun v => (S v).1) (rate 0 * (phic (ρ 0) (S τ) - (S τ).1)) τ ∧
        HasDerivAt (fun v => (S v).2) (rate 1 * (phic (ρ 1) (S τ) - (S τ).2)) τ)
    {n : ℕ} (r : Fin n → ℝ≥0) (hrs : ∀ i, r i ≤ s0)
    (h : Fin n → ℕ × ℕ → ℝ) (hh : ∀ i, ∃ C : ℝ, ∀ x, |h i x| ≤ C) :
    ∫ w, pw (S 0) (Z t w) * ∏ i, h i (Z (r i) w) ∂P =
      ∫ w, pw (S ((t : ℝ) - s0)) (Z s0 w) * ∏ i, h i (Z (r i) w) ∂P := by
  have hZm := hZ.1
  have hZr := hZ.2.1
  set H := fun w => ∏ i, h i (Z (r i) w) with hHdef
  have hHm : Measurable H := hist_meas hZm r h
  obtain ⟨CH, hCH0, hHb⟩ := hist_bdd (Z := Z) r h hh
  set CG := 2 * (rate 0 + rate 1) / (1 - q)
  have hr' : ∀ i, 0 ≤ rate i := fun i => (hr i).le
  have hS1 : ∀ τ, 0 ≤ (S τ).1 ∧ (S τ).1 ≤ 1 ∧ 0 ≤ (S τ).2 ∧ (S τ).2 ≤ 1 := fun τ =>
    ⟨(hSb τ).1, (hSb τ).2.1.trans hq1.le, (hSb τ).2.2.1, (hSb τ).2.2.2.trans hq1.le⟩
  have hpwb : ∀ τ z, |pw (S τ) z| ≤ q ^ z.1 * q ^ z.2 := fun τ z =>
    pw_bound (hSb τ).1 (hSb τ).2.1 (hSb τ).2.2.1 (hSb τ).2.2.2 z
  have hpw1 : ∀ τ z, |pw (S τ) z| ≤ 1 := fun τ z => (hpwb τ z).trans
    (mul_le_one₀ (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le))
  have hGeq : ∀ τ z, twoTypeGenerator rate ρ (pw (S τ)) z = Gs rate ρ (S τ) z := fun τ z =>
    G_pw rate ρ (hS1 τ).1 (hS1 τ).2.1 (hS1 τ).2.2.1 (hS1 τ).2.2.2 z
  have hGb : ∀ τ z, |Gs rate ρ (S τ) z| ≤ CG := fun τ z => by
    rw [← hGeq]; exact gen_bound rate hr' ρ hq0 hq1 _ (hpwb τ) z
  have hCG : 0 ≤ CG := (abs_nonneg _).trans (hGb 0 (0, 0))
  have hGsm : Measurable (fun p : (ℝ × ℝ) × (ℕ × ℕ) => Gs rate ρ p.1 p.2) :=
    measurable_from_prod_countable_left fun z => (Gs_cont rate ρ hmean z).measurable
  set Φ : ℝ → ℝ → ℝ := fun a b => ∫ w, pw (S a) (Z b.toNNReal w) * H w ∂P with hΦ
  set Ψ : ℝ → ℝ → ℝ := fun a u => ∫ w, Gs rate ρ (S a) (Z u.toNNReal w) * H w ∂P with hΨ
  have hFb : ∀ a u w, |Gs rate ρ (S a) (Z u w) * H w| ≤ CG * CH := fun a u w => by
    rw [abs_mul]; exact mul_le_mul (hGb _ _) (hHb w) (abs_nonneg _) hCG
  have hΨb : ∀ a u, |Ψ a u| ≤ CG * CH := fun a u =>
    abs_integral_le_bdd P _ _ fun w => hFb a _ w
  -- measurability
  have m1 : ∀ a, Measurable (fun p : ℝ × Ω => Gs rate ρ (S a) (Z p.1.toNNReal p.2) * H p.2) :=
    fun a => ((measurable_of_countable (Gs rate ρ (S a))).comp (meas_Zu hZm)).mul
      (hHm.comp measurable_snd)
  have m2 : ∀ u : ℝ≥0, Measurable (fun p : ℝ × Ω => Gs rate ρ (S p.1) (Z u p.2) * H p.2) :=
    fun u => (hGsm.comp ((hSc.measurable.comp measurable_fst).prodMk
      ((meas_Zt hZm u).comp measurable_snd))).mul (hHm.comp measurable_snd)
  have hi1 : ∀ a x y, IntervalIntegrable (Ψ a) volume x y := fun a x y =>
    ii_of_bdd _ ((m1 a).stronglyMeasurable.integral_prod_right (ν := P)).measurable _
      (hΨb a) x y
  have hi2 : ∀ b x y, IntervalIntegrable (fun v => Ψ v b) volume x y := fun b x y =>
    ii_of_bdd _ ((m2 b.toNNReal).stronglyMeasurable.integral_prod_right (ν := P)).measurable _
      (fun v => hΨb v b) x y
  have key := chi_const Φ Ψ t s0 t (CG * CH) hst hΨb hi1 hi2 ?_ ?_ ?_
  · simpa [hΦ, hHdef] using key
  · -- the martingale direction
    intro a x y hx hxy hy
    have hx0 : 0 ≤ x := (NNReal.coe_nonneg s0).trans hx
    have := mart_ext rate ρ P Z hr' hZ (pw (S a)) q hq0 hq1 (hpwb a) x.toNNReal y.toNNReal
      (Real.toNNReal_le_toNNReal hxy) r
      (fun i => (Real.le_toNNReal_iff_coe_le hx0).2 ((NNReal.coe_le_coe.2 (hrs i)).trans hx)) h hh
    rw [Real.coe_toNNReal _ hx0, Real.coe_toNNReal _ (hx0.trans hxy)] at this
    simp only [hΦ, hΨ, ← hGeq]
    exact this
  · -- the ODE direction
    intro b hb x y hx hxy hy
    simp only [sub_self] at hx
    set u := b.toNNReal
    have hft : ∀ z, pw (S y) z - pw (S x) z = ∫ v in x..y, Gs rate ρ (S v) z := by
      intro z
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        ((pw_cont z).comp hSc).continuousOn (fun v hv => ?_)
        (((Gs_cont rate ρ hmean z).comp hSc).intervalIntegrable _ _)).symm
      obtain ⟨d1, d2⟩ := hSd v ⟨hx.trans_lt hv.1, hv.2.trans_le hy⟩
      refine ((d1.fun_pow z.1).mul (d2.fun_pow z.2)).congr_deriv ?_
      simp only [Gs, Function.comp]; ring
    have hint : ∀ a, Integrable (fun w => pw (S a) (Z u w) * H w) P := fun a =>
      integrable_bdd _ (((measurable_of_countable (pw (S a))).comp (meas_Zt hZm u)).mul hHm) CH
        fun w => by
          rw [abs_mul]
          calc _ ≤ 1 * CH := mul_le_mul (hpw1 _ _) (hHb w) (abs_nonneg _) zero_le_one
            _ = CH := one_mul _
    have hFi : Integrable (Function.uncurry fun v w => Gs rate ρ (S v) (Z u w) * H w)
        ((volume.restrict (uIoc x y)).prod P) := by
      rw [uIoc_of_le hxy]
      exact integrable_bdd _ (m2 u) (CG * CH) fun p => hFb _ _ _
    simp only [hΦ, hΨ]
    rw [← integral_sub (hint y) (hint x), intervalIntegral_integral_swap hFi]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [← sub_mul, hft, intervalIntegral.integral_mul_const]
  · -- continuity
    intro b hb
    have hb0 : 0 ≤ b := (NNReal.coe_nonneg s0).trans hb.1
    set u := b.toNNReal
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => CG * CH)
      (Eventually.of_forall fun p => (((measurable_of_countable (Gs rate ρ (S p.1))).comp
        (meas_Zt hZm p.2.toNNReal)).mul hHm).aestronglyMeasurable)
      (Eventually.of_forall fun p => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact hFb _ _ _)
      (integrable_const _) (ae_of_all _ fun w => ?_)
    have hrc : ∀ᶠ v in 𝓝[≥] b, Z v.toNNReal w = Z u w := by
      have h1 : Tendsto (fun s => Z s w) (𝓝[Ici u] u) (pure (Z u w)) := by
        have := (hZr w).1 u
        rwa [ContinuousWithinAt, nhds_discrete] at this
      have h2 : Tendsto Real.toNNReal (𝓝[≥] b) (𝓝[Ici u] u) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(continuous_real_toNNReal.tendsto b).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact Real.toNNReal_le_toNNReal hv
      exact tendsto_pure.1 (h1.comp h2)
    have hcont : Tendsto (fun p : ℝ × ℝ => Gs rate ρ (S p.1) (Z u w) * H w)
        (𝓝 ((t : ℝ) - b) ×ˢ 𝓝[≥] b) (𝓝 (Gs rate ρ (S ((t : ℝ) - b)) (Z u w) * H w)) :=
      ((((Gs_cont rate ρ hmean _).comp hSc).continuousAt.tendsto).comp tendsto_fst).mul_const _
    refine hcont.congr' ?_
    filter_upwards [tendsto_snd.eventually hrc] with p hp
    rw [hp]

end dual

end K1TT

namespace K1TT

section closure
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X : Ω → ℕ × ℕ) (H : Ω → ℝ)

lemma Λ_int (hX : Measurable X) (hH : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (g : ℕ × ℕ → ℝ) (C : ℝ) (hg : ∀ z, |g z| ≤ C) (hC : 0 ≤ C) :
    Integrable (fun w => g (X w) * H w) P :=
  integrable_bdd _ (((measurable_of_countable g).comp hX).mul hH) (C * CH) fun w => by
    rw [abs_mul]; exact mul_le_mul (hg _) (hHb w) (abs_nonneg _) hC

lemma Λ_tendsto (hX : Measurable X) (hH : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (g : ℕ → ℕ × ℕ → ℝ) (g0 : ℕ × ℕ → ℝ) (C : ℝ) (hb : ∀ n z, |g n z| ≤ C)
    (hl : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (g0 z))) :
    Tendsto (fun n => ∫ w, g n (X w) * H w ∂P) atTop (𝓝 (∫ w, g0 (X w) * H w ∂P)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 (0, 0))
  refine tendsto_integral_of_dominated_convergence (fun _ => C * CH)
    (fun n => (((measurable_of_countable (g n)).comp hX).mul hH).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => (hl (X w)).mul_const _)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb _ _) (hHb w) (abs_nonneg _) hC

lemma Λ_lin (hX : Measurable X) (hH : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (g1 : ℕ × ℕ → ℝ) (hg1 : ∀ z, |g1 z| ≤ 1) (e : ℕ → ℕ × ℕ → ℝ) (he : ∀ j z, |e j z| ≤ 1)
    (c : ℝ) (d : ℕ → ℝ) (a : ℕ) :
    ∫ w, (c * g1 (X w) + ∑ j ∈ Finset.range a, d j * e j (X w)) * H w ∂P =
      c * (∫ w, g1 (X w) * H w ∂P) + ∑ j ∈ Finset.range a, d j * ∫ w, e j (X w) * H w ∂P := by
  have i1 := Λ_int P X H hX hH CH hHb g1 1 hg1 zero_le_one
  have i2 : ∀ j, Integrable (fun w => e j (X w) * H w) P := fun j =>
    Λ_int P X H hX hH CH hHb (e j) 1 (he j) zero_le_one
  have ex : ∀ w, (c * g1 (X w) + ∑ j ∈ Finset.range a, d j * e j (X w)) * H w =
      c * (g1 (X w) * H w) + ∑ j ∈ Finset.range a, d j * (e j (X w) * H w) := by
    intro w; rw [add_mul, Finset.sum_mul]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [ex]
  rw [integral_add (i1.const_mul c) (integrable_finsetSum _ fun j _ => (i2 j).const_mul _),
    integral_const_mul, integral_finsetSum _ fun j _ => (i2 j).const_mul _]
  simp_rw [integral_const_mul]

lemma Λ_finsum (hX : Measurable X) (hH : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) :
    ∫ w, (∑ y ∈ s, g y * (if y = X w then 1 else 0)) * H w ∂P =
      ∑ y ∈ s, g y * ∫ w, (if y = X w then 1 else 0) * H w ∂P := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← integral_const_mul]; congr 1; ext w; ring
  · intro y _
    have := Λ_int P X H hX hH CH hHb (fun z => if y = z then (1 : ℝ) else 0) 1
      (fun z => by split_ifs <;> simp) zero_le_one
    exact (this.const_mul (g y)).congr (ae_of_all _ fun w => by simp only; ring)

end closure

section closure2
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
  [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
  (X : Ω → ℕ × ℕ) (H : Ω → ℝ) (X' : Ω' → ℕ × ℕ) (H' : Ω' → ℝ)
  (hX : Measurable X) (hH : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
  (hX' : Measurable X') (hH' : Measurable H') (CH' : ℝ) (hHb' : ∀ w, |H' w| ≤ CH')

include hX hH hHb hX' hH' hHb' in
lemma good_lim (g : ℕ → ℕ × ℕ → ℝ) (g0 : ℕ × ℕ → ℝ) (C : ℝ) (hb : ∀ n z, |g n z| ≤ C)
    (hl : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (g0 z)))
    (hg : ∀ n, ∫ w, g n (X w) * H w ∂P = ∫ w, g n (X' w) * H' w ∂P') :
    ∫ w, g0 (X w) * H w ∂P = ∫ w, g0 (X' w) * H' w ∂P' := by
  have t1 := Λ_tendsto P X H hX hH CH hHb g g0 C hb hl
  have t2 := Λ_tendsto P' X' H' hX' hH' CH' hHb' g g0 C hb hl
  exact tendsto_nhds_unique t1 (t2.congr fun n => (hg n).symm)

include hX hH hHb hX' hH' hHb' in
lemma pgf1 (p : ℕ × ℕ → ℕ) (k : ℕ × ℕ → ℝ) (hk : ∀ z, |k z| ≤ 1)
    (hF : ∀ s : ℝ, 0 < s → s < 1 →
      ∫ w, s ^ p (X w) * k (X w) * H w ∂P = ∫ w, s ^ p (X' w) * k (X' w) * H' w ∂P')
    (a : ℕ) :
    ∫ w, (if p (X w) = a then k (X w) else 0) * H w ∂P =
      ∫ w, (if p (X' w) = a then k (X' w) else 0) * H' w ∂P' := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  set e : ℕ → ℕ × ℕ → ℝ := fun j z => if p z = j then k z else 0 with he
  have heb : ∀ j z, |e j z| ≤ 1 := fun j z => by
    simp only [he]; split_ifs
    · exact hk z
    · simp
  set gs : ℝ → ℕ × ℕ → ℝ := fun s z => if a ≤ p z then s ^ (p z - a) * k z else 0 with hgs
  have hgsb : ∀ s, 0 ≤ s → s ≤ 1 → ∀ z, |gs s z| ≤ 1 := fun s h0 h1 z => by
    simp only [hgs]; split_ifs
    · rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      exact mul_le_one₀ (pow_le_one₀ h0 h1) (abs_nonneg _) (hk z)
    · simp
  have hdec : ∀ s z, s ^ p z * k z = s ^ a * gs s z + ∑ j ∈ Finset.range a, s ^ j * e j z := by
    intro s z
    simp only [hgs, he]
    by_cases hpz : a ≤ p z
    · rw [if_pos hpz, Finset.sum_eq_zero fun j hj => by
        rw [if_neg (by simp at hj; omega)]; ring]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hpz]; ring
    · rw [if_neg hpz]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range a) (p z) (fun j => s ^ j * k z)]
      rw [if_pos (by simp; omega)]; ring
  have hgood : ∀ s, 0 < s → s < 1 →
      ∫ w, gs s (X w) * H w ∂P = ∫ w, gs s (X' w) * H' w ∂P' := by
    intro s hs0 hs1
    have l1 := Λ_lin P X H hX hH CH hHb (gs s) (hgsb s hs0.le hs1.le) e heb (s ^ a)
      (fun j => s ^ j) a
    have l2 := Λ_lin P' X' H' hX' hH' CH' hHb' (gs s) (hgsb s hs0.le hs1.le) e heb (s ^ a)
      (fun j => s ^ j) a
    simp_rw [← hdec] at l1 l2
    have ihs : ∀ j ∈ Finset.range a, s ^ j * ∫ w, e j (X w) * H w ∂P =
        s ^ j * ∫ w, e j (X' w) * H' w ∂P' := fun j hj => by
      rw [ih j (by simpa using hj)]
    rw [Finset.sum_congr rfl ihs] at l1
    have := hF s hs0 hs1
    rw [l1, l2] at this
    have hsa : s ^ a ≠ 0 := pow_ne_zero _ hs0.ne'
    exact mul_left_cancel₀ hsa (by linarith)
  refine good_lim P P' X H X' H' hX hH CH hHb hX' hH' CH' hHb'
    (fun n => gs (1 / ((n : ℝ) + 2))) (e a) 1
    (fun n z => hgsb _ (by positivity) (by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) z)
    (fun z => ?_) (fun n => hgood _ (by positivity) (by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2
        tendsto_natCast_atTop_atTop))
    exact h2
  simp only [hgs, he]
  by_cases hpz : a ≤ p z
  · simp only [if_pos hpz]
    have h0 : (0 : ℝ) ^ (p z - a) * k z = if p z = a then k z else 0 := by
      by_cases h : p z = a
      · simp [h]
      · rw [if_neg h, zero_pow (by omega), zero_mul]
    rw [← h0]
    exact (((continuous_pow (p z - a)).tendsto 0).comp hs).mul_const _
  · simp only [if_neg hpz, if_neg (show p z ≠ a by omega)]
    exact tendsto_const_nhds

include hX hH hHb hX' hH' hHb' in
lemma good_all (hF : ∀ s1 s2 : ℝ, 0 < s1 → s1 < 1 → 0 < s2 → s2 < 1 →
      ∫ w, pw (s1, s2) (X w) * H w ∂P = ∫ w, pw (s1, s2) (X' w) * H' w ∂P')
    (g : ℕ × ℕ → ℝ) (C : ℝ) (hg : ∀ z, |g z| ≤ C) :
    ∫ w, g (X w) * H w ∂P = ∫ w, g (X' w) * H' w ∂P' := by
  have st1 : ∀ s2 : ℝ, 0 < s2 → s2 < 1 → ∀ a : ℕ,
      ∫ w, (if (X w).1 = a then s2 ^ (X w).2 else 0) * H w ∂P =
        ∫ w, (if (X' w).1 = a then s2 ^ (X' w).2 else 0) * H' w ∂P' := by
    intro s2 h0 h1 a
    exact pgf1 P P' X H X' H' hX hH CH hHb hX' hH' CH' hHb' Prod.fst (fun z => s2 ^ z.2)
      (fun z => by rw [abs_of_nonneg (pow_nonneg h0.le _)]; exact pow_le_one₀ h0.le h1.le)
      (fun s hs0 hs1 => hF s s2 hs0 hs1 h0 h1) a
  have st2 : ∀ a b : ℕ,
      ∫ w, (if (X w).2 = b then (if (X w).1 = a then (1 : ℝ) else 0) else 0) * H w ∂P =
        ∫ w, (if (X' w).2 = b then (if (X' w).1 = a then (1 : ℝ) else 0) else 0) * H' w ∂P' := by
    intro a b
    refine pgf1 P P' X H X' H' hX hH CH hHb hX' hH' CH' hHb' Prod.snd
      (fun z => if z.1 = a then (1 : ℝ) else 0) (fun z => by split_ifs <;> simp)
      (fun s hs0 hs1 => ?_) b
    have e : ∀ z : ℕ × ℕ, s ^ z.2 * (if z.1 = a then (1 : ℝ) else 0) =
        if z.1 = a then s ^ z.2 else 0 := fun z => by split_ifs <;> simp
    simp_rw [e]
    exact st1 s hs0 hs1 a
  have eind : ∀ z y : ℕ × ℕ, (if z.2 = y.2 then (if z.1 = y.1 then (1 : ℝ) else 0) else 0) =
      if y = z then 1 else 0 := by
    intro z y
    by_cases h : y = z
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1 h2 <;> try rfl
      exact absurd (Prod.ext h2.symm h1.symm) h
  have st3 : ∀ y : ℕ × ℕ, ∫ w, (if y = X w then (1 : ℝ) else 0) * H w ∂P =
      ∫ w, (if y = X' w then (1 : ℝ) else 0) * H' w ∂P' := by
    intro y
    have := st2 y.1 y.2
    simp_rw [eind] at this
    exact this
  set gK : ℕ → ℕ × ℕ → ℝ := fun K z =>
    ∑ y ∈ Finset.range K ×ˢ Finset.range K, g y * (if y = z then 1 else 0) with hgK
  have hgK' : ∀ K z, gK K z = if z ∈ Finset.range K ×ˢ Finset.range K then g z else 0 := by
    intro K z
    simp only [hgK, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq' _ _ _
  have hC : 0 ≤ C := (abs_nonneg _).trans (hg (0, 0))
  refine good_lim P P' X H X' H' hX hH CH hHb hX' hH' CH' hHb' gK g C
    (fun K z => by rw [hgK']; split_ifs
                   · exact hg z
                   · simpa using hC)
    (fun z => tendsto_const_nhds.congr' ?_) (fun K => ?_)
  · filter_upwards [eventually_gt_atTop (max z.1 z.2)] with K hK
    rw [hgK', if_pos]
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨(le_max_left _ _).trans_lt hK, (le_max_right _ _).trans_lt hK⟩
  · show ∫ w, (∑ y ∈ Finset.range K ×ˢ Finset.range K, g y * (if y = X w then 1 else 0)) * H w ∂P
      = ∫ w, (∑ y ∈ Finset.range K ×ˢ Finset.range K, g y * (if y = X' w then 1 else 0)) * H' w ∂P'
    rw [Λ_finsum P X H hX hH CH hHb, Λ_finsum P' X' H' hX' hH' CH' hHb']
    exact Finset.sum_congr rfl fun y _ => by rw [st3 y]

end closure2

end K1TT

namespace K1TT

lemma snoc_prod {m : ℕ} (h' : Fin (m + 1) → ℕ × ℕ → ℝ) (φ : ℕ × ℕ → ℝ)
    (x : Fin (m + 1) → ℕ × ℕ) :
    φ (x (Fin.last m)) * ∏ i, h' i (x i) =
      ∏ i, (Fin.snoc (α := fun _ => ℕ × ℕ → ℝ) (fun i : Fin m => h' (Fin.castSucc i))
        (fun z => h' (Fin.last m) z * φ z) : Fin (m + 1) → ℕ × ℕ → ℝ) i (x i) := by
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

lemma claim {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZ : IsTwoTypeBranching rate ρ P Z) (hZ' : IsTwoTypeBranching rate ρ P' Z')
    (z₀ : ℕ × ℕ) (h₀ : ∀ w, Z 0 w = z₀) (h₀' : ∀ w, Z' 0 w = z₀) (m : ℕ) :
    ∀ (τ : Fin (m + 1) → ℝ≥0), Monotone τ → τ 0 = 0 →
      ∀ h : Fin (m + 1) → ℕ × ℕ → ℝ, (∀ i, ∃ C : ℝ, ∀ x, |h i x| ≤ C) →
        ∫ w, ∏ i, h i (Z (τ i) w) ∂P = ∫ w, ∏ i, h i (Z' (τ i) w) ∂P' := by
  induction m with
  | zero =>
    intro τ _ hτ0 h _
    simp [hτ0, h₀, h₀']
  | succ m ih =>
    intro τ hτ hτ0 h hh
    simp_rw [Fin.prod_univ_castSucc (n := m + 1)]
    set τ' : Fin (m + 1) → ℝ≥0 := fun i => τ (Fin.castSucc i) with hτ'def
    set h' : Fin (m + 1) → ℕ × ℕ → ℝ := fun i => h (Fin.castSucc i) with hh'def
    set t := τ (Fin.last (m + 1))
    set s0 := τ' (Fin.last m)
    have hτ' : Monotone τ' := hτ.comp Fin.strictMono_castSucc.monotone
    have hs0t : s0 ≤ t := hτ (Fin.le_last _)
    have hrs : ∀ i, τ' i ≤ s0 := fun i => hτ' (Fin.le_last i)
    have hh' : ∀ i, ∃ C : ℝ, ∀ x, |h' i x| ≤ C := fun i => hh _
    obtain ⟨CH, -, hHb⟩ := hist_bdd (Z := Z) τ' h' hh'
    obtain ⟨CH', -, hHb'⟩ := hist_bdd (Z := Z') τ' h' hh'
    obtain ⟨C, hC⟩ := hh (Fin.last (m + 1))
    have key := good_all P P' (Z t) (fun w => ∏ i, h' i (Z (τ' i) w)) (Z' t)
      (fun w => ∏ i, h' i (Z' (τ' i) w)) (meas_Zt hZ.1 t) (hist_meas hZ.1 τ' h') CH hHb
      (meas_Zt hZ'.1 t) (hist_meas hZ'.1 τ' h') CH' hHb' ?_ (h (Fin.last (m + 1))) C hC
    · calc _ = _ := integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
        _ = _ := key
        _ = _ := integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
    intro s1 s2 hs1 hs1' hs2 hs2'
    obtain ⟨S, q, hq0, hq1, hS0, hSc, hSb, hSd⟩ := ode_exists rate hrate ρ hmean (s1, s2)
      hs1.le hs1' hs2.le hs2' ((t : ℝ) - s0) (sub_nonneg.2 (NNReal.coe_le_coe.2 hs0t))
    have d1 := duality rate ρ P Z hrate hmean hZ S q hq0 hq1 hSc hSb s0 t hs0t hSd τ' hrs h' hh'
    have d2 := duality rate ρ P' Z' hrate hmean hZ' S q hq0 hq1 hSc hSb s0 t hs0t hSd τ' hrs h'
      hh'
    rw [hS0] at d1 d2
    rw [d1, d2]
    set h'' : Fin (m + 1) → ℕ × ℕ → ℝ :=
      Fin.snoc (α := fun _ => ℕ × ℕ → ℝ) (fun i : Fin m => h' (Fin.castSucc i))
        (fun z => h' (Fin.last m) z * pw (S ((t : ℝ) - s0)) z) with hh''def
    have e1 : ∀ w, pw (S ((t : ℝ) - s0)) (Z s0 w) * ∏ i, h' i (Z (τ' i) w) =
        ∏ i, h'' i (Z (τ' i) w) := fun w =>
      snoc_prod h' (pw (S ((t : ℝ) - s0))) (fun i => Z (τ' i) w)
    have e2 : ∀ w, pw (S ((t : ℝ) - s0)) (Z' s0 w) * ∏ i, h' i (Z' (τ' i) w) =
        ∏ i, h'' i (Z' (τ' i) w) := fun w =>
      snoc_prod h' (pw (S ((t : ℝ) - s0))) (fun i => Z' (τ' i) w)
    simp_rw [e1, e2]
    refine ih τ' hτ' (by simpa [hτ'def] using hτ0) h'' (fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨C1, hC1⟩ := hh' (Fin.last m)
      refine ⟨C1 * 1, fun x => ?_⟩
      simp only [hh''def, Fin.snoc_last, abs_mul]
      have hpw1 : |pw (S ((t : ℝ) - s0)) x| ≤ 1 :=
        (pw_bound (hSb _).1 (hSb _).2.1 (hSb _).2.2.1 (hSb _).2.2.2 x).trans
          (mul_le_one₀ (pow_le_one₀ hq0 hq1.le) (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le))
      exact mul_le_mul (hC1 x) hpw1 (abs_nonneg _) ((abs_nonneg _).trans (hC1 x))
    | cast j =>
      obtain ⟨C1, hC1⟩ := hh' (Fin.castSucc j)
      exact ⟨C1, fun x => by simpa [hh''def, Fin.snoc_castSucc] using hC1 x⟩

end K1TT

open K1TT in
theorem solution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i))
    (hmpos : ∀ i, 0 < ∫ k, (k.1 : ℝ) ∂ρ i ∧ 0 < ∫ k, (k.2 : ℝ) ∂ρ i)
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZ : IsTwoTypeBranching rate ρ P Z) (hZ' : IsTwoTypeBranching rate ρ P' Z')
    (z₀ : ℕ × ℕ) (h₀ : ∀ w, Z 0 w = z₀) (h₀' : ∀ w, Z' 0 w = z₀)
    (k : ℕ) (t : Fin k → ℝ≥0) :
    Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P' := by
  have hm : Measurable (fun w i => Z (t i) w) := measurable_pi_lambda _ fun i => meas_Zt hZ.1 (t i)
  have hm' : Measurable (fun w i => Z' (t i) w) :=
    measurable_pi_lambda _ fun i => meas_Zt hZ'.1 (t i)
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.map_apply hm (measurableSet_singleton y),
    Measure.map_apply hm' (measurableSet_singleton y)]
  set A := (fun w i => Z (t i) w) ⁻¹' {y}
  set A' := (fun w i => Z' (t i) w) ⁻¹' {y}
  have hA : MeasurableSet A := hm (measurableSet_singleton y)
  have hA' : MeasurableSet A' := hm' (measurableSet_singleton y)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hA,
    ← integral_indicator_one hA']
  set hy : Fin k → ℕ × ℕ → ℝ := fun i z => if z = y i then 1 else 0
  have eA : ∀ w, A.indicator 1 w = ∏ i, hy i (Z (t i) w) := by
    intro w
    simp only [A, hy, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  have eA' : ∀ w, A'.indicator 1 w = ∏ i, hy i (Z' (t i) w) := by
    intro w
    simp only [A', hy, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp_rw [eA, eA']
  set σ := Tuple.sort t
  have hσ := Tuple.monotone_sort t
  set τ : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (t ∘ σ) with hτdef
  set h : Fin (k + 1) → ℕ × ℕ → ℝ :=
    Fin.cons (α := fun _ => ℕ × ℕ → ℝ) (fun _ => 1) (fun j => hy (σ j)) with hhdef
  have eP : ∀ (X : ℝ≥0 → ℕ × ℕ), ∏ i, hy i (X (t i)) = ∏ i, h i (X (τ i)) := by
    intro X
    rw [Fin.prod_univ_succ]
    simp only [hhdef, hτdef, Fin.cons_zero, Fin.cons_succ, one_mul, Function.comp]
    exact (Equiv.prod_comp σ (fun i => hy i (X (t i)))).symm
  simp_rw [fun w => eP (fun s => Z s w), fun w => eP (fun s => Z' s w)]
  refine claim rate hrate ρ hmean P P' Z Z' hZ hZ' z₀ h₀ h₀' k τ ?_ (by simp [hτdef]) h ?_
  · intro i j hij
    induction i using Fin.cases with
    | zero => simp [hτdef]
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (by simp [Fin.succ_ne_zero])
      | succ j' =>
        simp only [hτdef, Fin.cons_succ, Function.comp]
        exact hσ (Fin.succ_le_succ_iff.1 hij)
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨1, fun x => by simp [hhdef]⟩
    | succ j => exact ⟨1, fun x => by simp only [hhdef, Fin.cons_succ, hy]; split_ifs <;> simp⟩
