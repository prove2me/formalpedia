-- Prove2me | solution 1 for AMPLowDeg.RankOne.post_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:27:25.778854+00:00
-- url     : https://prove2.me/submissions/79852581-4a66-4dbb-82c3-03b53eb1721a

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLD_FC
open AMPLowDeg.RankOne

/-- polynomial-bound predicate -/
def PB (g : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ L : ℕ, ∀ x : ℝ, |g x| ≤ C * (1 + |x|) ^ L

lemma PB.nonneg {g : ℝ → ℝ} (h : PB g) : ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ x, |g x| ≤ C * (1 + |x|) ^ L := by
  obtain ⟨C, L, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, L, fun x => (hC x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma pow_mono_one (x : ℝ) {L M : ℕ} (h : L ≤ M) : (1 + |x|) ^ L ≤ (1 + |x|) ^ M :=
  pow_le_pow_right₀ (by linarith [abs_nonneg x]) h

lemma PB.add {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x + g x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hf.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hg.nonneg
  refine ⟨C1 + C2, L1 + L2, fun x => ?_⟩
  have a := hC1 x; have b := hC2 x
  have e1 := pow_mono_one x (Nat.le_add_right L1 L2)
  have e2 := pow_mono_one x (Nat.le_add_left L2 L1)
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C1 * (1 + |x|) ^ L1 + C2 * (1 + |x|) ^ L2 := add_le_add a b
    _ ≤ C1 * (1 + |x|) ^ (L1 + L2) + C2 * (1 + |x|) ^ (L1 + L2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 h1) (mul_le_mul_of_nonneg_left e2 h2)
    _ = (C1 + C2) * (1 + |x|) ^ (L1 + L2) := by ring

lemma PB.mul {f g : ℝ → ℝ} (hf : PB f) (hg : PB g) : PB (fun x => f x * g x) := by
  obtain ⟨C1, h1, L1, hC1⟩ := hf.nonneg
  obtain ⟨C2, h2, L2, hC2⟩ := hg.nonneg
  refine ⟨C1 * C2, L1 + L2, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |f x| * |g x| ≤ (C1 * (1 + |x|) ^ L1) * (C2 * (1 + |x|) ^ L2) :=
        mul_le_mul (hC1 x) (hC2 x) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + |x|) ^ L1 * (1 + |x|) ^ L2) := by ring

lemma PB.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : PB f) : PB (fun x => c * f x) :=
  PB.mul ⟨|c|, 0, fun x => by simp⟩ hf

lemma PB.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact PB.add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PB.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, PB (f i)) :
    PB (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, fun x => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact PB.mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PB.congr {f g : ℝ → ℝ} (hf : PB f) (h : ∀ x, |g x| ≤ |f x|) : PB g := by
  obtain ⟨C, L, hC⟩ := hf; exact ⟨C, L, fun x => (h x).trans (hC x)⟩

lemma polySmooth_iff (f : ℝ → ℝ) : PolySmooth f ↔
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ j, PB (iteratedDeriv j f) := Iff.rfl

lemma ps_deriv {f : ℝ → ℝ} (hf : PolySmooth f) : PolySmooth (deriv f) := by
  refine ⟨?_, fun j => ?_⟩
  · exact (contDiff_infty_iff_deriv.mp hf.1).2
  · have := hf.2 (j + 1); rwa [iteratedDeriv_succ'] at this

lemma ps_iteratedDeriv {f : ℝ → ℝ} (j : ℕ) (hf : PolySmooth f) : PolySmooth (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ps_deriv ih

lemma ps_const (c : ℝ) : PolySmooth (fun _ => c) := by
  refine ⟨contDiff_const, fun j => ⟨|c|, 0, fun x => ?_⟩⟩
  rw [iteratedDeriv_const]; split_ifs <;> simp

lemma ps_id : PolySmooth (fun x => x) := by
  refine ⟨contDiff_id, fun j => ?_⟩
  rcases j with _ | _ | j
  · exact ⟨1, 1, fun x => by simp⟩
  · exact ⟨1, 0, fun x => by simp⟩
  · refine ⟨0, 0, fun x => ?_⟩
    have : iteratedDeriv (j + 2) (fun x : ℝ => x) = fun _ => 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have h1 : deriv (fun x : ℝ => x) = fun _ => 1 := by funext; simp
      rw [h1]; have h2 : deriv (fun _ : ℝ => (1:ℝ)) = fun _ => 0 := by funext; simp
      rw [h2]; funext y; rw [iteratedDeriv_const]; simp
    simp [this]

lemma ps_mul {f g : ℝ → ℝ} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun j => ?_⟩
  have hb : PB (fun x => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (j - i) g x|) := by
    apply PB.finset_sum; intro i _
    exact PB.mul (PB.const_mul _ (PB.congr (hf.2 i) fun x => by simp)) (PB.congr (hg.2 (j - i)) fun x => by simp)
  refine hb.congr fun x => ?_
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf.1 hg.1 x (n := j)
    (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  refine h.trans (le_trans (le_refl _) (le_abs_self _))

lemma ps_add {f g : ℝ → ℝ} (hf : PolySmooth f) (hg : PolySmooth g) :
    PolySmooth (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun j => ?_⟩
  have : iteratedDeriv j (fun x => f x + g x) = fun x => iteratedDeriv j f x + iteratedDeriv j g x := by
    funext x
    exact iteratedDeriv_add (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.1.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [this]; exact PB.add (hf.2 j) (hg.2 j)


/-- quadratic bound -/
lemma quad_le (b y s : ℝ) (hs : 0 < s) : b * y - s * y ^ 2 / 2 ≤ b ^ 2 / (2 * s) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - s * y)]

lemma pow_le_fact_exp (m : ℕ) (x : ℝ) : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
  have := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) m
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)] at this; linarith

lemma key_bound (s : ℝ) (hs : 0 < s) (m : ℕ) (x h : ℝ) :
    |x| ^ m * Real.exp (h * x - s * x ^ 2 / 2) ≤
      (m.factorial : ℝ) * Real.exp ((|h| + 1) ^ 2 / (2 * s)) := by
  have h1 := pow_le_fact_exp m x
  have h2 : |x| + (h * x - s * x ^ 2 / 2) ≤ (|h| + 1) ^ 2 / (2 * s) := by
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hhx : h * x ≤ |h| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have := quad_le (|h| + 1) |x| s hs
    nlinarith
  calc |x| ^ m * Real.exp (h * x - s * x ^ 2 / 2)
      ≤ ((m.factorial : ℝ) * Real.exp |x|) * Real.exp (h * x - s * x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp (|x| + (h * x - s * x ^ 2 / 2)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)

lemma meas_e (s h : ℝ) (k : ℕ) : Measurable (fun x : ℝ => x ^ k * Real.exp (h * x - s * x ^ 2 / 2)) := by
  fun_prop

lemma integrable_e (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (h * x - s * x ^ 2 / 2)) π := by
  refine Integrable.mono' (integrable_const ((k.factorial : ℝ) * Real.exp ((|h| + 1) ^ 2 / (2 * s))))
    (meas_e s h k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact key_bound s hs k x h

lemma integrable_exp (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    Integrable (fun x : ℝ => Real.exp (h * x - s * x ^ 2 / 2)) π := by
  simpa using integrable_e π s hs 0 h

/-- unnormalized moments -/
noncomputable def Nm (π : Measure ℝ) (s : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∫ x, x ^ k * Real.exp (h * x - s * x ^ 2 / 2) ∂π

lemma post_eq_tilted (π : Measure ℝ) (s h : ℝ) :
    post π s h = π.tilted (fun x => h * x - s * x ^ 2 / 2) := rfl

lemma Zpart_eq (π : Measure ℝ) (s h : ℝ) : Zpart π s h = Nm π s 0 h := by
  simp [Zpart, Nm]

lemma Zpart_pos (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    0 < Zpart π s h :=
  integral_exp_pos (integrable_exp π s hs h)

lemma post_prob (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    IsProbabilityMeasure (post π s h) := by
  rw [post_eq_tilted]; exact isProbabilityMeasure_tilted (integrable_exp π s hs h)

lemma integral_post (π : Measure ℝ) (s h : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(post π s h) = (∫ x, g x * Real.exp (h * x - s * x ^ 2 / 2) ∂π) / Zpart π s h := by
  rw [post_eq_tilted, integral_tilted]
  simp only [smul_eq_mul]
  rw [← integral_div]; congr 1; funext x; unfold Zpart; ring

lemma muPost_eq (π : Measure ℝ) (s : ℝ) (k : ℕ) (h : ℝ) :
    muPost π s k h = Nm π s k h / Nm π s 0 h := by
  rw [muPost, integral_post, Zpart_eq]; rfl

lemma integrable_post (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    Integrable (fun x : ℝ => x ^ k) (post π s h) := by
  rw [post_eq_tilted, integrable_tilted_iff (integrable_exp π s hs h)]
  simpa [smul_eq_mul, mul_comm] using integrable_e π s hs k h

lemma Nm_hasDerivAt (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h0 : ℝ) :
    HasDerivAt (Nm π s k) (Nm π s (k + 1) h0) h0 := by
  have hball : Metric.ball h0 1 ∈ nhds h0 := Metric.ball_mem_nhds h0 one_pos
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π) (x₀ := h0) hball
    (F := fun h x => x ^ k * Real.exp (h * x - s * x ^ 2 / 2))
    (F' := fun h x => x ^ (k + 1) * Real.exp (h * x - s * x ^ 2 / 2))
    (bound := fun _ => ((k + 1).factorial : ℝ) * Real.exp ((|h0| + 2) ^ 2 / (2 * s)))
    (Filter.Eventually.of_forall fun h => (meas_e s h k).aestronglyMeasurable)
    (integrable_e π s hs k h0) (meas_e s h0 (k + 1)).aestronglyMeasurable
    (ae_of_all _ fun x h hh => ?_) (integrable_const _) (ae_of_all _ fun x h _ => ?_)
  · exact this.2
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    refine (key_bound s hs (k + 1) x h).trans ?_
    have : |h - h0| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have : |h| ≤ |h0| + 1 := by
      have := abs_sub_abs_le_abs_sub h h0; linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [abs_nonneg h]
  · have h1 : HasDerivAt (fun h : ℝ => h * x - s * x ^ 2 / 2) x h := by
      simpa using ((hasDerivAt_id h).mul_const x).sub_const (s * x ^ 2 / 2)
    have h2 := (h1.exp).const_mul (x ^ k)
    exact h2.congr_deriv (by ring)

lemma Nm0_pos (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (h : ℝ) :
    0 < Nm π s 0 h := by rw [← Zpart_eq]; exact Zpart_pos π s hs h

lemma muPost_hasDerivAt (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) (h : ℝ) :
    HasDerivAt (muPost π s k) (muPost π s (k + 1) h - muPost π s 1 h * muPost π s k h) h := by
  have e : muPost π s k = fun h => Nm π s k h / Nm π s 0 h := funext (muPost_eq π s k)
  rw [e]
  have hd := (Nm_hasDerivAt π s hs k h).div (Nm_hasDerivAt π s hs 0 h) (Nm0_pos π s hs h).ne'
  refine hd.congr_deriv ?_
  simp only [muPost_eq, zero_add]
  have := (Nm0_pos π s hs h).ne'
  field_simp

lemma exists_Icc_pos (π : Measure ℝ) [IsProbabilityMeasure π] :
    ∃ L : ℝ, 0 < L ∧ 0 < π.real (Set.Icc (-L) L) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ n : ℕ, π (Set.Icc (-((n:ℝ)+1)) ((n:ℝ)+1)) = 0 := by
    intro n
    have := hcon ((n:ℝ)+1) (by positivity)
    have h2 : π.real (Set.Icc (-((n:ℝ)+1)) ((n:ℝ)+1)) = 0 := le_antisymm this measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h2
  have hU : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Icc (-((n:ℝ)+1)) ((n:ℝ)+1) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    refine ⟨n, ?_, ?_⟩ <;> [have := neg_abs_le x; have := le_abs_self x] <;> linarith
  have : π Set.univ = 0 := by rw [hU]; exact measure_iUnion_null h0
  simp at this

lemma Z_lower (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (L : ℝ) (hL : 0 < L)
    (h : ℝ) : π.real (Set.Icc (-L) L) * Real.exp (-(L * |h|) - s * L ^ 2 / 2) ≤ Nm π s 0 h := by
  have hint := integrable_exp π s hs h
  have h1 : π.real (Set.Icc (-L) L) * Real.exp (-(L * |h|) - s * L ^ 2 / 2) ≤
      ∫ x in Set.Icc (-L) L, Real.exp (h * x - s * x ^ 2 / 2) ∂π := by
    rw [mul_comm]
    refine setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top π _) ?_ hint.integrableOn
    intro x hx
    apply Real.exp_le_exp.mpr
    have hxL : |x| ≤ L := abs_le.mpr ⟨hx.1, hx.2⟩
    have h2 : -(L * |h|) ≤ h * x := by
      have : |h * x| ≤ L * |h| := by rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg x]
      linarith [neg_abs_le (h * x)]
    have h3 : s * x ^ 2 / 2 ≤ s * L ^ 2 / 2 := by
      have : x ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      have := mul_le_mul_of_nonneg_left this hs.le
      linarith
    linarith
  refine h1.trans ?_
  rw [Nm]; simp only [pow_zero, one_mul]
  exact setIntegral_le_integral hint (ae_of_all _ fun x => (Real.exp_pos _).le)

lemma pt_bound (s : ℝ) (hs : 0 < s) (L : ℝ) (hL : 0 < L) (k : ℕ) (h x : ℝ) :
    |x| ^ k * Real.exp (h * x - s * x ^ 2 / 2) ≤
      (max (max 1 L) (4 / s)) ^ k * (1 + |h|) ^ k * Real.exp (h * x - s * x ^ 2 / 2)
      + (k.factorial : ℝ) * Real.exp (s * L ^ 2 / 2) * Real.exp (-(L * |h|) - s * L ^ 2 / 2) := by
  set B := max (max 1 L) (4 / s) with hB
  have hB1 : L ≤ B := le_trans (le_max_right 1 L) (le_max_left _ _)
  have hB4 : 4 / s ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans (le_max_left 1 L |>.trans' zero_le_one) (le_max_left _ _)
  have he := Real.exp_pos (h * x - s * x ^ 2 / 2)
  have hrest : 0 ≤ (k.factorial : ℝ) * Real.exp (s * L ^ 2 / 2) * Real.exp (-(L * |h|) - s * L ^ 2 / 2) := by positivity
  by_cases hx : |x| ≤ B * (1 + |h|)
  · have : |x| ^ k ≤ B ^ k * (1 + |h|) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx k
    nlinarith
  · push Not at hx
    have h1h : 1 ≤ 1 + |h| := by linarith [abs_nonneg h]
    have hxL : L ≤ |x| := by nlinarith
    have hsx : 4 * (1 + |h|) ≤ s * |x| := by
      have : 4 / s * (1 + |h|) ≤ |x| := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hs] at this; linarith
    have hhx : h * x ≤ |h| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hexp : |x| + (h * x - s * x ^ 2 / 2) ≤ -(L * |h|) := by
      rw [hx2]; nlinarith [abs_nonneg h, abs_nonneg x]
    have : |x| ^ k * Real.exp (h * x - s * x ^ 2 / 2) ≤
        (k.factorial : ℝ) * Real.exp (s * L ^ 2 / 2) * Real.exp (-(L * |h|) - s * L ^ 2 / 2) := by
      calc |x| ^ k * Real.exp (h * x - s * x ^ 2 / 2)
          ≤ ((k.factorial : ℝ) * Real.exp |x|) * Real.exp (h * x - s * x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (pow_le_fact_exp k x) he.le
        _ = (k.factorial : ℝ) * Real.exp (|x| + (h * x - s * x ^ 2 / 2)) := by rw [Real.exp_add]; ring
        _ ≤ (k.factorial : ℝ) * Real.exp (-(L * |h|)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have : 0 ≤ B ^ k * (1 + |h|) ^ k * Real.exp (h * x - s * x ^ 2 / 2) := by positivity
    linarith

lemma muPost_growth (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) :
    PB (muPost π s k) := by
  obtain ⟨L, hL, hp⟩ := exists_Icc_pos π
  set p := π.real (Set.Icc (-L) L)
  set B := max (max 1 L) (4 / s)
  set c0 := (k.factorial : ℝ) * Real.exp (s * L ^ 2 / 2)
  refine ⟨B ^ k + c0 / p, k, fun h => ?_⟩
  set E := Real.exp (-(L * |h|) - s * L ^ 2 / 2)
  have hZ := Nm0_pos π s hs h
  have hZl := Z_lower π s hs L hL h
  have hN : |Nm π s k h| ≤ B ^ k * (1 + |h|) ^ k * Nm π s 0 h + c0 * E := by
    rw [Nm]
    refine (abs_integral_le_integral_abs).trans ?_
    have hi1 := integrable_exp π s hs h
    calc ∫ x, |x ^ k * Real.exp (h * x - s * x ^ 2 / 2)| ∂π
        ≤ ∫ x, (B ^ k * (1 + |h|) ^ k * Real.exp (h * x - s * x ^ 2 / 2) + c0 * E) ∂π := by
          apply integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
            ((hi1.const_mul _).add (integrable_const _))
          refine ae_of_all _ fun x => ?_
          simp only
          rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact pt_bound s hs L hL k h x
      _ = B ^ k * (1 + |h|) ^ k * Nm π s 0 h + c0 * E := by
          rw [integral_add (hi1.const_mul _) (integrable_const _), integral_const_mul,
            integral_const]
          simp [Nm]
  have hE : E ≤ Nm π s 0 h / p := by rw [le_div_iff₀ hp]; linarith
  have hc0 : 0 ≤ c0 := by positivity
  have h1h : 1 ≤ (1 + |h|) ^ k := one_le_pow₀ (by linarith [abs_nonneg h])
  rw [muPost_eq, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |Nm π s k h| ≤ B ^ k * (1 + |h|) ^ k * Nm π s 0 h + c0 * E := hN
    _ ≤ B ^ k * (1 + |h|) ^ k * Nm π s 0 h + c0 * (Nm π s 0 h / p) := by gcongr
    _ = (B ^ k * (1 + |h|) ^ k + c0 / p) * Nm π s 0 h := by field_simp
    _ ≤ (B ^ k + c0 / p) * (1 + |h|) ^ k * Nm π s 0 h := by
        apply mul_le_mul_of_nonneg_right _ hZ.le
        have : 0 ≤ c0 / p := by positivity
        nlinarith

noncomputable def Aalg (π : Measure ℝ) (s : ℝ) : Subalgebra ℝ (ℝ → ℝ) :=
  Algebra.adjoin ℝ (Set.range (muPost π s))

lemma mem_A_prop (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) {f : ℝ → ℝ}
    (hf : f ∈ Aalg π s) : Differentiable ℝ f ∧ deriv f ∈ Aalg π s ∧ PB f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨fun h => (muPost_hasDerivAt π s hs k h).differentiableAt, ?_, muPost_growth π s hs k⟩
    have : deriv (muPost π s k) = muPost π s (k + 1) - muPost π s 1 * muPost π s k :=
      funext fun h => (muPost_hasDerivAt π s hs k h).deriv
    rw [this]
    exact sub_mem (Algebra.subset_adjoin ⟨k + 1, rfl⟩)
      (mul_mem (Algebra.subset_adjoin ⟨1, rfl⟩) (Algebra.subset_adjoin ⟨k, rfl⟩))
  | algebraMap r =>
    have e : algebraMap ℝ (ℝ → ℝ) r = fun _ => r := rfl
    rw [e]
    refine ⟨differentiable_const _, ?_, ⟨|r|, 0, fun x => by simp⟩⟩
    have : deriv (fun _ : ℝ => r) = 0 := by funext x; simp
    rw [this]; exact zero_mem _
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_, PB.add hf.2.2 hg.2.2⟩
    have : deriv (f + g) = deriv f + deriv g := funext fun x => deriv_add (hf.1 x) (hg.1 x)
    rw [this]; exact add_mem hf.2.1 hg.2.1
  | mul f g hfm hgm hf hg =>
    refine ⟨hf.1.mul hg.1, ?_, PB.mul hf.2.2 hg.2.2⟩
    have : deriv (f * g) = deriv f * g + f * deriv g := funext fun x => deriv_mul (hf.1 x) (hg.1 x)
    rw [this]; exact add_mem (mul_mem hf.2.1 hgm) (mul_mem hfm hg.2.1)

lemma iter_mem (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (j : ℕ) {f : ℝ → ℝ}
    (hf : f ∈ Aalg π s) : iteratedDeriv j f ∈ Aalg π s := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact (mem_A_prop π s hs ih).2.1

lemma contDiff_mem (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∀ f ∈ Aalg π s, ContDiff ℝ n f := by
  induction n with
  | zero => intro f hf; exact contDiff_zero.mpr (mem_A_prop π s hs hf).1.continuous
  | succ n ih =>
    intro f hf
    have H := mem_A_prop π s hs hf
    have : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f :=
      contDiff_succ_iff_deriv.mpr ⟨H.1, fun h => absurd h (by simp), ih _ H.2.1⟩
    exact_mod_cast this

lemma muPost_polySmooth (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) (k : ℕ) :
    PolySmooth (muPost π s k) := by
  have hk : muPost π s k ∈ Aalg π s := Algebra.subset_adjoin ⟨k, rfl⟩
  refine ⟨contDiff_infty.mpr fun n => contDiff_mem π s hs n _ hk, fun j => ?_⟩
  exact (mem_A_prop π s hs (iter_mem π s hs j hk)).2.2

lemma pi_moment (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s)
    (n : ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i) := by
  have : ∀ i, IsProbabilityMeasure (post π s (h i)) := fun i => post_prob π s hs (h i)
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ k i)

theorem post_regular_main (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    (∀ h : ℝ, IsProbabilityMeasure (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), Integrable (fun x : ℝ => x ^ k) (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), HasDerivAt (muPost π s k)
      (muPost π s (k + 1) h - muPost π s 1 h * muPost π s k h) h) ∧
    (∀ k : ℕ, PolySmooth (muPost π s k)) ∧
    eta π s = muPost π s 1 ∧
    (∀ (n : ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i)) :=
  ⟨post_prob π s hs, integrable_post π s hs, muPost_hasDerivAt π s hs, muPost_polySmooth π s hs,
    funext fun h => by simp [eta, muPost], pi_moment π s hs⟩

end AMPLD_FC

open AMPLowDeg.RankOne

theorem solution (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    (∀ h : ℝ, IsProbabilityMeasure (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), Integrable (fun x : ℝ => x ^ k) (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), HasDerivAt (muPost π s k)
      (muPost π s (k + 1) h - muPost π s 1 h * muPost π s k h) h) ∧
    (∀ k : ℕ, PolySmooth (muPost π s k)) ∧
    eta π s = muPost π s 1 ∧
    (∀ (n : ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i)) :=
  AMPLD_FC.post_regular_main π s hs
