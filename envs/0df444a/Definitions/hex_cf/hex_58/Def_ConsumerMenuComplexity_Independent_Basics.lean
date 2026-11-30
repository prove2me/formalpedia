-- Prove2me | Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
-- name    : ConsumerMenuComplexity_Independent_Basics
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:04.412217+00:00
-- url     : https://prove2.me/theorems/cf5865ec-b249-5f5d-b5bf-794c74c5bd89
-- title:
--   Basic toolkit: IC subgradients, envelope integrals, prior plumbing, structured menus
-- statement:
--   Shared toolkit for the independent-values lower bound of Goldner–Mohan–Phung.
--
--   For a two-item mechanism $M$ with allocation $x^M(v)\in[0,1]^2$ and payment $p^M(v)\ge 0$, write $u^M(v)=x_1^M(v)v_1+x_2^M(v)v_2-p^M(v)$ and $u^M(a,b)$ for the type $(a,b)$. The file collects:
--
--   1. Coordinate formulas for $u^M$, the subgradient form of incentive compatibility
--   $$u^M(w)\ \ge\ u^M(v)+x^M(v)\cdot(w-v),$$
--   the bounds $0\le u^M(v)\le v_1+v_2$, $u^M(0,0)=0$, coordinatewise monotonicity and the 1-Lipschitz property of $u^M$ in each coordinate, and measurability of $u^M$ for admissible mechanisms.
--   2. A one-dimensional envelope identity: if $\varphi(y)\ge\varphi(x)+g(x)(y-x)$ for all $x,y\in[a,b]$, then $g$ is integrable on $[a,b]$ and
--   $$\int_a^b g(x)\,dx=\varphi(b)-\varphi(a).$$
--   Applied along coordinate lines this gives $u^M(y,b)-u^M(x,b)=\int_x^y x^M_1(t,b)\,dt$ and the analogous identity in the second coordinate (Theorem 2.1 in integrated form).
--   3. Measure-theoretic plumbing: integrals against the product law $D_1\times D_2$, the law with density $f$, and $U(0,1)$, and the fact that these are probability measures.
--   4. Menu facts: an admissible mechanism selects from its own offered menu; a mechanism that selects from a valid menu is admissible; and for a structured menu with free item-2 lottery $(0,d,0)$,
--   $$u^M(v_1,v_2)=\max\{u^M(v_1,0),\ d\,v_2\}.$$
--
--   These are the routine facts used repeatedly in the proofs of Lemmas 5.2–5.4, Lemma B.1, Lemma B.2 and Theorem 5.6.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 #10), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, §2 Theorem 2.1 (PDF p.7), eq. (5) (PDF p.16), §5.1-5.2 (PDF p.16-19)

import Mathlib
import Definitions.hex_1d.hex_f0.Def_ConsumerMenuComplexity_Independent_DensityConditions
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent
namespace Basics

@[simp] lemma typeAt_zero (a b : ℝ≥0) : typeAt a b 0 = a := rfl
@[simp] lemma typeAt_one (a b : ℝ≥0) : typeAt a b 1 = b := rfl

lemma typeAt_eta (v : TypeSpace) : typeAt (v 0) (v 1) = v := by
  funext i; fin_cases i <;> rfl

lemma measurable_typeAt : Measurable (fun p : ℝ≥0 × ℝ≥0 => typeAt p.1 p.2) := by
  apply measurable_pi_lambda
  intro i; fin_cases i
  · exact measurable_fst
  · exact measurable_snd

lemma utility_eq (M : Mechanism) (v : TypeSpace) :
    utility M v = M.q v 0 * (v 0 : ℝ) + M.q v 1 * (v 1 : ℝ) - M.s v := by
  simp [utility, MultiItemRev.BundlingOpt.buyerPayoff, Fin.sum_univ_two]

lemma optionUtility_eq (o : Option) (v : TypeSpace) :
    optionUtility o v = o.1 0 * (v 0 : ℝ) + o.1 1 * (v 1 : ℝ) - o.2 := by
  simp [optionUtility, Fin.sum_univ_two]

lemma utility_eq_optionUtility (M : Mechanism) (v : TypeSpace) :
    utility M v = optionUtility (selected M v) v := by
  rw [utility_eq, optionUtility_eq]; rfl

section adm
variable {M : Mechanism} (hM : Admissible M)
include hM

lemma q_nonneg (v : TypeSpace) (i : Fin 2) : 0 ≤ M.q v i := (hM.1 v i).1
lemma q_le_one (v : TypeSpace) (i : Fin 2) : M.q v i ≤ 1 := (hM.1 v i).2
lemma q_sum_le (v : TypeSpace) : M.q v 0 + M.q v 1 ≤ 1 := hM.2.1 v
lemma s_nonneg (v : TypeSpace) : 0 ≤ M.s v := hM.2.2.2.2.1 v
lemma utility_nonneg (v : TypeSpace) : 0 ≤ utility M v := hM.2.2.2.1 v

/-- IC as a subgradient inequality. -/
lemma ic (v w : TypeSpace) :
    utility M v + M.q v 0 * ((w 0 : ℝ) - v 0) + M.q v 1 * ((w 1 : ℝ) - v 1) ≤ utility M w := by
  have h := hM.2.2.1 w v
  simp only [Fin.sum_univ_two] at h
  have h2 : MultiItemRev.BundlingOpt.buyerPayoff M w = utility M w := rfl
  rw [h2] at h
  rw [utility_eq]; linarith

lemma ic_option (v w : TypeSpace) : optionUtility (selected M v) w ≤ utility M w := by
  have h := hM.2.2.1 w v
  exact h

lemma utility_le (v : TypeSpace) : utility M v ≤ (v 0 : ℝ) + v 1 := by
  rw [utility_eq]
  have h0 := q_le_one hM v 0; have h1 := q_le_one hM v 1
  have := s_nonneg hM v
  have a0 : (0:ℝ) ≤ v 0 := (v 0).2; have a1 : (0:ℝ) ≤ v 1 := (v 1).2
  nlinarith

lemma utility_zero : utility M (typeAt 0 0) = 0 := by
  apply le_antisymm _ (utility_nonneg hM _)
  rw [utility_eq]; simp only [typeAt_zero, typeAt_one, NNReal.coe_zero, mul_zero, zero_add]
  linarith [s_nonneg hM (typeAt 0 0)]

lemma measurable_q (i : Fin 2) : Measurable (fun v => M.q v i) :=
  (measurable_pi_apply i).comp hM.2.2.2.2.2.1

lemma measurable_utility : Measurable (utility M) := by
  have : utility M = fun v => M.q v 0 * (v 0 : ℝ) + M.q v 1 * (v 1 : ℝ) - M.s v := by
    funext v; exact utility_eq M v
  rw [this]
  have hs := hM.2.2.2.2.2.2
  have h0 := measurable_q hM 0; have h1 := measurable_q hM 1
  fun_prop

lemma utility_mono0 (b : ℝ≥0) {a a' : ℝ≥0} (h : a ≤ a') :
    utility M (typeAt a b) ≤ utility M (typeAt a' b) := by
  have := ic hM (typeAt a b) (typeAt a' b)
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero, add_zero] at this
  have : 0 ≤ M.q (typeAt a b) 0 * ((a' : ℝ) - a) :=
    mul_nonneg (q_nonneg hM _ _) (by simp [h])
  linarith

lemma utility_mono1 (a : ℝ≥0) {b b' : ℝ≥0} (h : b ≤ b') :
    utility M (typeAt a b) ≤ utility M (typeAt a b') := by
  have := ic hM (typeAt a b) (typeAt a b')
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero] at this
  have : 0 ≤ M.q (typeAt a b) 1 * ((b' : ℝ) - b) :=
    mul_nonneg (q_nonneg hM _ _) (by simp [h])
  linarith

lemma utility_lip0 (b a a' : ℝ≥0) :
    |utility M (typeAt a' b) - utility M (typeAt a b)| ≤ |(a' : ℝ) - a| := by
  have h1 := ic hM (typeAt a b) (typeAt a' b)
  have h2 := ic hM (typeAt a' b) (typeAt a b)
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero, add_zero] at h1 h2
  have q1 := q_nonneg hM (typeAt a b) 0; have q2 := q_le_one hM (typeAt a b) 0
  have q3 := q_nonneg hM (typeAt a' b) 0; have q4 := q_le_one hM (typeAt a' b) 0
  rw [abs_le]
  rcases le_total (a : ℝ) a' with h | h
  · rw [abs_of_nonneg (by linarith)]; constructor <;> nlinarith
  · rw [abs_of_nonpos (by linarith)]; constructor <;> nlinarith

lemma utility_lip1 (a b b' : ℝ≥0) :
    |utility M (typeAt a b') - utility M (typeAt a b)| ≤ |(b' : ℝ) - b| := by
  have h1 := ic hM (typeAt a b) (typeAt a b')
  have h2 := ic hM (typeAt a b') (typeAt a b)
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero, add_zero] at h1 h2
  have q1 := q_nonneg hM (typeAt a b) 1; have q2 := q_le_one hM (typeAt a b) 1
  have q3 := q_nonneg hM (typeAt a b') 1; have q4 := q_le_one hM (typeAt a b') 1
  rw [abs_le]
  rcases le_total (b : ℝ) b' with h | h
  · rw [abs_of_nonneg (by linarith)]; constructor <;> nlinarith
  · rw [abs_of_nonpos (by linarith)]; constructor <;> nlinarith

end adm

/-- Fundamental theorem of calculus for a function with a subgradient selection. -/
theorem envelope_interval_integral (φ g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, φ x + g x * (y - x) ≤ φ y) :
    IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = φ b - φ a := by
  have hmono : MonotoneOn g (Set.Icc a b) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have h1 := h x hx y hy
    have h2 := h y hy x hx
    have : g x * (y - x) ≤ g y * (y - x) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hint : IntervalIntegrable g volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [Set.uIcc_of_le hab]
  refine ⟨hint, ?_⟩
  have hgab : g a ≤ g b := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have key : ∀ n : ℕ, 0 < n →
      |(∫ x in a..b, g x) - (φ b - φ a)| ≤ (g b - g a) * ((b - a) / n) := by
    intro n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    set st := (b - a) / n with hst
    have hst0 : 0 ≤ st := div_nonneg (by linarith) hnpos.le
    set xs : ℕ → ℝ := fun i => a + i * st with hxs
    have hx0 : xs 0 = a := by simp [xs]
    have hxn : xs n = b := by
      simp only [xs, st]; field_simp; ring
    have hstep : ∀ i, xs (i+1) - xs i = st := by intro i; simp only [xs]; push_cast; ring
    have hmem : ∀ i ≤ n, xs i ∈ Set.Icc a b := by
      intro i hi
      have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      constructor
      · simp only [xs]; nlinarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) hst0]
      · simp only [xs]
        have : (i:ℝ) * st ≤ n * st := mul_le_mul_of_nonneg_right hi' hst0
        have hn' : (n:ℝ) * st = b - a := by simp only [st]; field_simp
        linarith
    have hle : ∀ i, xs i ≤ xs (i+1) := by intro i; linarith [hstep i]
    have hpiece : ∀ i < n, IntervalIntegrable g volume (xs i) (xs (i+1)) := by
      intro i hi
      apply MonotoneOn.intervalIntegrable
      rw [Set.uIcc_of_le (hle i)]
      exact hmono.mono (Set.Icc_subset_Icc (hmem i hi.le).1 (hmem (i+1) hi).2)
    have hsumI : ∑ i ∈ Finset.range n, ∫ x in xs i..xs (i+1), g x = ∫ x in a..b, g x := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hpiece, hx0, hxn]
    have hsumφ : ∑ i ∈ Finset.range n, (φ (xs (i+1)) - φ (xs i)) = φ b - φ a := by
      rw [Finset.sum_range_sub (fun i => φ (xs i)), hx0, hxn]
    have hsumg : ∑ i ∈ Finset.range n, (g (xs (i+1)) - g (xs i)) * st = (g b - g a) * st := by
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun i => g (xs i)), hx0, hxn]
    have hIlo : ∀ i < n, g (xs i) * st ≤ ∫ x in xs i..xs (i+1), g x := by
      intro i hi
      have := intervalIntegral.integral_mono_on (hle i) intervalIntegrable_const (hpiece i hi)
        (fun x hx => hmono (hmem i hi.le)
          ⟨(hmem i hi.le).1.trans hx.1, hx.2.trans (hmem (i+1) hi).2⟩ hx.1)
      simpa [intervalIntegral.integral_const, hstep, mul_comm] using this
    have hIhi : ∀ i < n, ∫ x in xs i..xs (i+1), g x ≤ g (xs (i+1)) * st := by
      intro i hi
      have := intervalIntegral.integral_mono_on (hle i) (hpiece i hi) intervalIntegrable_const
        (fun x hx => hmono ⟨(hmem i hi.le).1.trans hx.1, hx.2.trans (hmem (i+1) hi).2⟩
          (hmem (i+1) hi) hx.2)
      simpa [intervalIntegral.integral_const, hstep, mul_comm] using this
    have hφlo : ∀ i < n, g (xs i) * st ≤ φ (xs (i+1)) - φ (xs i) := by
      intro i hi
      have := h (xs i) (hmem i hi.le) (xs (i+1)) (hmem (i+1) hi)
      rw [hstep] at this; linarith
    have hφhi : ∀ i < n, φ (xs (i+1)) - φ (xs i) ≤ g (xs (i+1)) * st := by
      intro i hi
      have := h (xs (i+1)) (hmem (i+1) hi) (xs i) (hmem i hi.le)
      have e : xs i - xs (i+1) = -st := by linarith [hstep i]
      rw [e] at this; linarith
    rw [abs_le]; constructor
    · have := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range n) =>
        (show (φ (xs (i+1)) - φ (xs i)) - (∫ x in xs i..xs (i+1), g x) ≤
          (g (xs (i+1)) - g (xs i)) * st by
          have := hφhi i (Finset.mem_range.1 hi); have := hIlo i (Finset.mem_range.1 hi); nlinarith))
      rw [Finset.sum_sub_distrib, hsumφ, hsumI, hsumg] at this
      linarith
    · have := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range n) =>
        (show (∫ x in xs i..xs (i+1), g x) - (φ (xs (i+1)) - φ (xs i)) ≤
          (g (xs (i+1)) - g (xs i)) * st by
          have := hφlo i (Finset.mem_range.1 hi); have := hIhi i (Finset.mem_range.1 hi); nlinarith))
      rw [Finset.sum_sub_distrib, hsumφ, hsumI, hsumg] at this
      linarith
  by_contra hne
  have hpos : 0 < |(∫ x in a..b, g x) - (φ b - φ a)| := abs_pos.2 (sub_ne_zero.2 hne)
  set D := |(∫ x in a..b, g x) - (φ b - φ a)|
  set C := (g b - g a) * (b - a) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by linarith) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / D)
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg hC0 hpos.le) hn
    exact_mod_cast this
  have := key n hn0
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  rw [show (g b - g a) * ((b - a) / n) = C / n by rw [hC]; ring] at this
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hnpos] at this
  linarith

section lines
variable {M : Mechanism} (hM : Admissible M)
include hM

/-- Envelope identity along the first coordinate. -/
lemma line0_integral (b : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => M.q (typeAt t.toNNReal b) 0) volume x y ∧
    ∫ t in x..y, M.q (typeAt t.toNNReal b) 0 =
      utility M (typeAt y.toNNReal b) - utility M (typeAt x.toNNReal b) := by
  apply envelope_interval_integral (fun t => utility M (typeAt t.toNNReal b)) _ x y hxy
  intro s hs t ht
  have := ic hM (typeAt s.toNNReal b) (typeAt t.toNNReal b)
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero, add_zero] at this
  rw [Real.coe_toNNReal _ (hx.trans hs.1), Real.coe_toNNReal _ (hx.trans ht.1)] at this
  exact this

/-- Envelope identity along the second coordinate. -/
lemma line1_integral (a : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t : ℝ => M.q (typeAt a t.toNNReal) 1) volume x y ∧
    ∫ t in x..y, M.q (typeAt a t.toNNReal) 1 =
      utility M (typeAt a y.toNNReal) - utility M (typeAt a x.toNNReal) := by
  apply envelope_interval_integral (fun t => utility M (typeAt a t.toNNReal)) _ x y hxy
  intro s hs t ht
  have := ic hM (typeAt a s.toNNReal) (typeAt a t.toNNReal)
  simp only [typeAt_zero, typeAt_one, sub_self, mul_zero, add_zero] at this
  rw [Real.coe_toNNReal _ (hx.trans hs.1), Real.coe_toNNReal _ (hx.trans ht.1)] at this
  exact this

end lines

/-! Measure plumbing. -/

lemma integral_productLaw (D₁ D₂ : Measure ℝ≥0) (g : TypeSpace → ℝ)
    (hg : AEStronglyMeasurable g (productLaw D₁ D₂)) :
    ∫ v, g v ∂(productLaw D₁ D₂) = ∫ p, g (typeAt p.1 p.2) ∂(D₁.prod D₂) := by
  unfold productLaw
  rw [integral_map measurable_typeAt.aemeasurable hg]

lemma integrable_productLaw_iff (D₁ D₂ : Measure ℝ≥0) (g : TypeSpace → ℝ)
    (hg : AEStronglyMeasurable g (productLaw D₁ D₂)) :
    Integrable g (productLaw D₁ D₂) ↔ Integrable (fun p : ℝ≥0 × ℝ≥0 => g (typeAt p.1 p.2)) (D₁.prod D₂) := by
  unfold productLaw
  exact integrable_map_measure hg measurable_typeAt.aemeasurable

instance productLaw_isProb (D₁ D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    [IsProbabilityMeasure D₂] : IsProbabilityMeasure (productLaw D₁ D₂) := by
  unfold productLaw
  exact Measure.isProbabilityMeasure_map measurable_typeAt.aemeasurable

lemma uniformLaw_isProb : IsProbabilityMeasure uniformLaw := by
  unfold uniformLaw
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
    constructor; simp
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

lemma integral_uniformLaw (g : ℝ≥0 → ℝ) (hg : Measurable g) :
    ∫ x, g x ∂uniformLaw = ∫ t in Set.Ioo (0:ℝ) 1, g t.toNNReal := by
  unfold uniformLaw
  rw [integral_map measurable_real_toNNReal.aemeasurable hg.aestronglyMeasurable]

lemma integral_densityLaw (f : ℝ → ℝ) (hf : IsDensity f) (g : ℝ≥0 → ℝ) (hg : Measurable g) :
    ∫ x, g x ∂(densityLaw f) = ∫ t in Set.Ioi (0:ℝ), f t * g t.toNNReal := by
  unfold densityLaw
  rw [integral_map measurable_real_toNNReal.aemeasurable hg.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (hf.1.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hf.2.1 _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  simp only [Set.mem_Ioi, not_lt] at ht
  simp [hf.2.2.1 t ht]

lemma densityLaw_isProb (f : ℝ → ℝ) (hf : IsDensity f) : IsProbabilityMeasure (densityLaw f) := by
  unfold densityLaw
  have : IsProbabilityMeasure (volume.withDensity (fun v => ENNReal.ofReal (f v))) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hf.2.2.2
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

/-! Menus. -/

lemma selects_offered {M : Mechanism} (hM : Admissible M) :
    ValidMenu (offered M) ∧ Selects (offered M) M := by
  refine ⟨⟨Or.inr rfl, ?_⟩, ?_⟩
  · rintro o (⟨v, rfl⟩ | ho)
    · exact ⟨fun i => ⟨q_nonneg hM v i, q_le_one hM v i⟩, q_sum_le hM v, s_nonneg hM v⟩
    · rw [Set.mem_singleton_iff] at ho; subst ho
      refine ⟨fun i => ?_, ?_, ?_⟩ <;> simp [nullOption, option]
      fin_cases i <;> simp
  · intro v
    refine ⟨Or.inl ⟨v, rfl⟩, ?_⟩
    rintro o (⟨w, rfl⟩ | ho)
    · exact ic_option hM w v
    · rw [Set.mem_singleton_iff] at ho; subst ho
      simp [optionUtility, nullOption, option, utility_nonneg hM v]

lemma admissible_of_selects {S : Set Option} {M : Mechanism} (hS : ValidMenu S) (hsel : Selects S M)
    (hq : Measurable M.q) (hs : Measurable M.s) : Admissible M := by
  have hv : ∀ v, ValidOption (selected M v) := fun v => hS.2 _ (hsel v).1
  refine ⟨fun v i => (hv v).1 i, fun v => (hv v).2.1, ?_, ?_, fun v => (hv v).2.2, hq, hs⟩
  · intro v w
    have := (hsel v).2 _ (hsel w).1
    exact this
  · intro v
    have := (hsel v).2 _ hS.1
    have h0 : optionUtility nullOption v = 0 := by simp [optionUtility, nullOption, option]
    rw [h0] at this; exact this

/-- In a structured menu, utility is the max of the item-1 axis utility and the free lottery. -/
lemma structured_utility {S : Set Option} {M : Mechanism} {d : ℝ} (hS : ValidMenu S)
    (hsel : Selects S M) (hst : Structured S d) (v : TypeSpace) :
    utility M v = max (utility M (typeAt (v 0) 0)) (d * v 1) := by
  have key : ∀ o ∈ S, optionUtility o v = max (optionUtility o (typeAt (v 0) 0)) (optionUtility o v) ∨
      o = option 0 d 0 := by
    intro o ho
    by_cases h1 : o.1 1 = 0
    · left
      have : optionUtility o v = optionUtility o (typeAt (v 0) 0) := by
        simp [optionUtility_eq, h1]
      rw [this, max_self]
    · right; exact hst.2.2.2.2 o ho h1
  have hd : optionUtility (option 0 d 0) v = d * v 1 := by
    simp [optionUtility_eq, option]
  have hd0 : optionUtility (option 0 d 0) (typeAt (v 0) 0) = 0 := by
    simp [optionUtility_eq, option]
  apply le_antisymm
  · -- utility M v is attained by the selected option
    rw [utility_eq_optionUtility]
    have hmem := (hsel v).1
    by_cases h1 : (selected M v).1 1 = 0
    · have : optionUtility (selected M v) v = optionUtility (selected M v) (typeAt (v 0) 0) := by
        simp [optionUtility_eq, h1]
      rw [this]
      exact le_max_of_le_left ((hsel _).2 _ hmem)
    · rw [hst.2.2.2.2 _ hmem h1, hd]; exact le_max_right _ _
  · apply max_le
    · rw [utility_eq_optionUtility (M := M) (typeAt (v 0) 0)]
      have hmem := (hsel (typeAt (v 0) 0)).1
      by_cases h1 : (selected M (typeAt (v 0) 0)).1 1 = 0
      · have : optionUtility (selected M (typeAt (v 0) 0)) (typeAt (v 0) 0) =
            optionUtility (selected M (typeAt (v 0) 0)) v := by
          simp [optionUtility_eq, h1]
        rw [this]; exact (hsel v).2 _ hmem
      · rw [hst.2.2.2.2 _ hmem h1, hd0]
        have := (hsel v).2 _ hS.1
        simpa [optionUtility, nullOption, option] using this
    · rw [← hd]; exact (hsel v).2 _ hst.2.2.2.1

end Basics
end ConsumerMenuComplexity.Independent


