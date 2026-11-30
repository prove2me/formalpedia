-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_poisson_hellinger
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:09.562794+00:00
-- url     : https://prove2.me/submissions/0a84a961-88d4-4846-9a05-d0e0b8560824

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory IdentityTesting39.ExactRadius
open scoped BigOperators ENNReal NNReal Nat

namespace HellP

/-- Product formula for sums over `Fin k → ℕ` in `ℝ≥0∞`. -/
lemma tsum_prod_fin : ∀ (k : ℕ) (F : Fin k → ℕ → ℝ≥0∞),
    ∑' x : Fin k → ℕ, ∏ i, F i (x i) = ∏ i, ∑' m, F i m
  | 0, F => by simp
  | k+1, F => by
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ℕ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_prod_fin k (fun i => F i.succ), ENNReal.tsum_mul_right]

lemma tsum_prod_pi {ι : Type} [Fintype ι] (F : ι → ℕ → ℝ≥0∞) :
    ∑' x : ι → ℕ, ∏ i, F i (x i) = ∏ i, ∑' m, F i m := by
  classical
  let e := Fintype.equivFin ι
  have h1 := tsum_prod_fin (Fintype.card ι) (fun j => F (e.symm j))
  rw [← (Equiv.piCongrLeft (fun _ => ℕ) e.symm).tsum_eq] at *
  have : ∀ y : Fin (Fintype.card ι) → ℕ,
      ∏ i, F i ((Equiv.piCongrLeft (fun _ => ℕ) e.symm) y i) = ∏ j, F (e.symm j) (y j) := by
    intro y
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Equiv.piCongrLeft_apply_apply]
  simp_rw [this, h1]
  exact e.symm.prod_comp (fun i => ∑' m, F i m)

/-- Real nonnegative version. -/
lemma tsum_prod_pi_real {ι : Type} [Fintype ι] (h : ι → ℕ → ℝ) (h0 : ∀ i m, 0 ≤ h i m)
    (hs : ∀ i, Summable (h i)) :
    HasSum (fun x : ι → ℕ => ∏ i, h i (x i)) (∏ i, ∑' m, h i m) := by
  have key : ∑' x : ι → ℕ, ENNReal.ofReal (∏ i, h i (x i)) =
      ENNReal.ofReal (∏ i, ∑' m, h i m) := by
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => h0 i _)]
    rw [tsum_prod_pi (fun i m => ENNReal.ofReal (h i m)), ENNReal.ofReal_prod_of_nonneg (fun i _ => tsum_nonneg (h0 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (h0 i) (hs i)]
  have hne : ∑' x : ι → ℕ, ENNReal.ofReal (∏ i, h i (x i)) ≠ ∞ := by
    rw [key]; exact ENNReal.ofReal_ne_top
  have hsum := ENNReal.summable_toReal hne
  simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 i _)] at hsum
  convert hsum.hasSum using 1
  have k2 := congrArg ENNReal.toReal key
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => tsum_nonneg (h0 i))] at k2
  simp_rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => h0 i _)] at k2
  exact k2.symm

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

lemma pmf_hasSum (μ : Measure X) [IsProbabilityMeasure μ] :
    HasSum (fun x => (μ {x}).toReal) 1 := by
  have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, measure_univ] at h
  have hne : ∑' x, μ {x} ≠ ∞ := by rw [h]; exact ENNReal.one_ne_top
  have := (ENNReal.summable_toReal hne).hasSum
  rwa [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ _), h, ENNReal.toReal_one] at this

lemma pmf_set (μ : Measure X) [IsProbabilityMeasure μ] (A : Set X) (hA : MeasurableSet A) :
    (μ A).toReal = ∑' x, A.indicator (fun x => (μ {x}).toReal) x := by
  rw [← Measure.tsum_indicator_apply_singleton μ A hA,
    ENNReal.tsum_toReal_eq (fun x => by
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx, measure_ne_top])]
  congr 1; ext x; by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

/-- Total variation is controlled by the Bhattacharyya coefficient on a countable space. -/
lemma tv_le_bc (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MarkovChainCLT.tvDist μ ν ≤
      Real.sqrt (2 * (1 - ∑' x, Real.sqrt ((μ {x}).toReal * (ν {x}).toReal))) := by
  set f := fun x => (μ {x}).toReal with hfdef
  set g := fun x => (ν {x}).toReal with hgdef
  have hf := pmf_hasSum μ
  have hg := pmf_hasSum ν
  have f0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have g0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hsf := hf.summable
  have hsg := hg.summable
  set BC := ∑' x, Real.sqrt (f x * g x) with hBC
  have hfg_le : ∀ x, Real.sqrt (f x * g x) ≤ (f x + g x)/2 := by
    intro x
    rw [Real.sqrt_mul (f0 x)]
    have := Real.sq_sqrt (f0 x); have := Real.sq_sqrt (g0 x)
    nlinarith [sq_nonneg (Real.sqrt (f x) - Real.sqrt (g x))]
  have hsbc : Summable fun x => Real.sqrt (f x * g x) :=
    Summable.of_nonneg_of_le (fun x => Real.sqrt_nonneg _) hfg_le ((hsf.add hsg).div_const 2)
  have hsq : ∀ x, (Real.sqrt (f x) - Real.sqrt (g x))^2 = f x + g x - 2 * Real.sqrt (f x * g x) := by
    intro x; rw [Real.sqrt_mul (f0 x)]
    linear_combination Real.sq_sqrt (f0 x) + Real.sq_sqrt (g0 x)
  have hsq' : ∀ x, (Real.sqrt (f x) + Real.sqrt (g x))^2 = f x + g x + 2 * Real.sqrt (f x * g x) := by
    intro x; rw [Real.sqrt_mul (f0 x)]
    linear_combination Real.sq_sqrt (f0 x) + Real.sq_sqrt (g0 x)
  have hm : HasSum (fun x => (Real.sqrt (f x) - Real.sqrt (g x))^2) (2 - 2*BC) := by
    simp_rw [hsq]
    have := (hf.add hg).sub (hsbc.hasSum.mul_left 2)
    rw [show (2:ℝ) - 2*BC = 1 + 1 - 2 * BC by ring]; exact this
  have hp : HasSum (fun x => (Real.sqrt (f x) + Real.sqrt (g x))^2) (2 + 2*BC) := by
    simp_rw [hsq']
    have := (hf.add hg).add (hsbc.hasSum.mul_left 2)
    rw [show (2:ℝ) + 2*BC = 1 + 1 + 2 * BC by ring]; exact this
  have hBC0 : 0 ≤ BC := tsum_nonneg fun x => Real.sqrt_nonneg _
  have hBC1 : BC ≤ 1 := by
    have := hasSum_le hfg_le hsbc.hasSum ((hf.add hg).div_const 2)
    linarith
  -- L1 bound
  have habs : Summable fun x => |f x - g x| := (hsf.sub hsg).abs
  have hL1 : ∑' x, |f x - g x| ≤ Real.sqrt (2 - 2*BC) * Real.sqrt (2 + 2*BC) := by
    refine Real.tsum_le_of_sum_le (fun x => abs_nonneg _) fun s => ?_
    calc ∑ x ∈ s, |f x - g x|
        = ∑ x ∈ s, |Real.sqrt (f x) - Real.sqrt (g x)| * (Real.sqrt (f x) + Real.sqrt (g x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have : f x - g x = (Real.sqrt (f x) - Real.sqrt (g x)) * (Real.sqrt (f x) + Real.sqrt (g x)) := by
            linear_combination (-1:ℝ) * Real.sq_sqrt (f0 x) + Real.sq_sqrt (g0 x)
          rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      _ ≤ Real.sqrt (∑ x ∈ s, |Real.sqrt (f x) - Real.sqrt (g x)|^2) *
            Real.sqrt (∑ x ∈ s, (Real.sqrt (f x) + Real.sqrt (g x))^2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
          simp_rw [sq_abs]
          gcongr
          · exact hm.summable.sum_le_tsum s (fun x _ => sq_nonneg _) |>.trans hm.tsum_eq.le
          · exact hp.summable.sum_le_tsum s (fun x _ => sq_nonneg _) |>.trans hp.tsum_eq.le
  have hprod : Real.sqrt (2 - 2*BC) * Real.sqrt (2 + 2*BC) ≤ 2 * Real.sqrt (2 * (1 - BC)) := by
    rw [← Real.sqrt_mul (by linarith)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [show (2:ℝ) * Real.sqrt (2 * (1 - BC)) = Real.sqrt (4 * (2 * (1 - BC))) by
      rw [Real.sqrt_mul (show (0:ℝ) ≤ 4 by norm_num), h4]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine csSup_le ⟨|(μ ∅).toReal - (ν ∅).toReal|, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  rw [pmf_set μ A hA, pmf_set ν A hA]
  set F := fun x => f x - g x with hF
  have hsF : Summable F := hsf.sub hsg
  have hsFa : Summable fun x => |F x| := habs
  have e0 : ∑' x, F x = 0 := by rw [hF, hsf.tsum_sub hsg, hf.tsum_eq, hg.tsum_eq]; ring
  have ea : ∑' x, A.indicator f x - ∑' x, A.indicator g x = ∑' x, A.indicator F x := by
    rw [← (hsf.indicator A).tsum_sub (hsg.indicator A)]
    congr 1; ext x; by_cases hx : x ∈ A <;> simp [Set.indicator, hx, hF, f, g]
  have eab : ∑' x, A.indicator F x + ∑' x, Aᶜ.indicator F x = 0 := by
    rw [← (hsF.indicator A).tsum_add (hsF.indicator Aᶜ)]
    simp_rw [Set.indicator_self_add_compl_apply]; exact e0
  have ha : |∑' x, A.indicator F x| ≤ ∑' x, A.indicator (fun x => |F x|) x := by
    have hn : ∀ x, ‖A.indicator F x‖ = A.indicator (fun x => |F x|) x := fun x => by
      by_cases hx : x ∈ A <;> simp [hx, Real.norm_eq_abs]
    have := norm_tsum_le_tsum_norm ((hsFa.indicator A).congr (fun x => (hn x).symm))
    rw [Real.norm_eq_abs] at this; simpa only [hn] using this
  have hb : |∑' x, Aᶜ.indicator F x| ≤ ∑' x, Aᶜ.indicator (fun x => |F x|) x := by
    have hn : ∀ x, ‖Aᶜ.indicator F x‖ = Aᶜ.indicator (fun x => |F x|) x := fun x => by
      by_cases hx : x ∈ Aᶜ <;> simp [hx, Real.norm_eq_abs]
    have := norm_tsum_le_tsum_norm ((hsFa.indicator Aᶜ).congr (fun x => (hn x).symm))
    rw [Real.norm_eq_abs] at this; simpa only [hn] using this
  have hab : ∑' x, A.indicator (fun x => |F x|) x + ∑' x, Aᶜ.indicator (fun x => |F x|) x =
      ∑' x, |F x| := by
    rw [← (hsFa.indicator A).tsum_add (hsFa.indicator Aᶜ)]
    simp_rw [Set.indicator_self_add_compl_apply]
  rw [ea]
  have hb' : |∑' x, Aᶜ.indicator F x| = |∑' x, A.indicator F x| := by
    rw [show ∑' x, Aᶜ.indicator F x = -∑' x, A.indicator F x by linarith, abs_neg]
  have h2 : 2 * |∑' x, A.indicator F x| ≤ ∑' x, |F x| := by linarith
  have := hL1.trans hprod
  linarith


/-- Bhattacharyya coefficient of two Poisson laws. -/
lemma poi_bc (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasSum (fun m : ℕ => Real.sqrt ((Real.exp (-x) * x ^ m / (m)!) * (Real.exp (-y) * y ^ m / (m)!)))
      (Real.exp (-(Real.sqrt x - Real.sqrt y)^2/2)) := by
  set r := Real.sqrt x * Real.sqrt y with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrr : r^2 = x*y := by rw [hr, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hterm : ∀ m : ℕ, Real.sqrt ((Real.exp (-x) * x ^ m / (m)!) * (Real.exp (-y) * y ^ m / (m)!))
      = Real.exp (r - (x+y)/2) * (Real.exp (-r) * r ^ m / (m)!) := by
    intro m
    have hsq : (Real.exp (-x) * x ^ m / (m)!) * (Real.exp (-y) * y ^ m / (m)!) =
        (Real.exp (-(x+y)/2) * r^m / (m)!)^2 := by
      have e1 : Real.exp (-x) * Real.exp (-y) = Real.exp (-(x+y)/2) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : (r^m)^2 = x^m * y^m := by rw [← pow_mul, mul_comm m 2, pow_mul, hrr, mul_pow]
      rw [div_pow, mul_pow, e2, ← e1]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    rw [show Real.exp (r - (x+y)/2) * (Real.exp (-r) * r ^ m / (m)!) =
      (Real.exp (r - (x+y)/2) * Real.exp (-r)) * r ^ m / (m)! by ring, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm]
  have h1 := hasSum_one_poissonMeasure (Real.toNNReal r)
  rw [Real.coe_toNNReal _ hr0] at h1
  have h2 := h1.mul_left (Real.exp (r - (x+y)/2))
  rw [mul_one] at h2
  have hsq : (Real.sqrt x - Real.sqrt y)^2 = x + y - 2*r := by
    rw [hr]; linear_combination Real.sq_sqrt hx + Real.sq_sqrt hy
  have he : Real.exp (-(Real.sqrt x - Real.sqrt y)^2/2) = Real.exp (r - (x+y)/2) := by
    congr 1; rw [hsq]; ring
  rw [he]; exact h2

lemma sqrt_rate (n a : ℝ) (hn : 0 ≤ n) :
    Real.sqrt ((Real.toNNReal (n * a) : ℝ)) = Real.sqrt n * Real.sqrt a := by
  rw [Real.coe_toNNReal']
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left (mul_nonneg hn ha), Real.sqrt_mul hn]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hn ha.le), Real.sqrt_zero,
      Real.sqrt_eq_zero'.2 ha.le, mul_zero]

end HellP

open HellP in
theorem solution {ι : Type} [Fintype ι] (n : ℝ) (hn : 0 ≤ n) (a b : ι → ℝ) :
    MarkovChainCLT.tvDist (poissonExperiment n a) (poissonExperiment n b) ≤
      Real.sqrt (n * ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2) := by
  haveI : IsProbabilityMeasure (poissonExperiment n a) := by
    unfold poissonExperiment; infer_instance
  haveI : IsProbabilityMeasure (poissonExperiment n b) := by
    unfold poissonExperiment; infer_instance
  refine (tv_le_bc _ _).trans (Real.sqrt_le_sqrt ?_)
  set α : ι → ℝ := fun i => (Real.toNNReal (n * a i) : ℝ)
  set β : ι → ℝ := fun i => (Real.toNNReal (n * b i) : ℝ)
  have hα : ∀ i, 0 ≤ α i := fun i => NNReal.coe_nonneg _
  have hβ : ∀ i, 0 ≤ β i := fun i => NNReal.coe_nonneg _
  set h : ι → ℕ → ℝ := fun i m =>
    Real.sqrt ((Real.exp (-α i) * α i ^ m / (m)!) * (Real.exp (-β i) * β i ^ m / (m)!)) with hh
  have hsing : ∀ (c : ι → ℝ) (x : ι → ℕ), ((poissonExperiment n c) {x}).toReal =
      ∏ i, Real.exp (-(Real.toNNReal (n * c i) : ℝ)) * (Real.toNNReal (n * c i) : ℝ) ^ x i / (x i)! := by
    intro c x
    rw [poissonExperiment, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  have hBC : ∑' x : ι → ℕ, Real.sqrt (((poissonExperiment n a) {x}).toReal *
      ((poissonExperiment n b) {x}).toReal) = ∏ i, Real.exp (-(Real.sqrt (α i) - Real.sqrt (β i))^2/2) := by
    have hx : ∀ x : ι → ℕ, Real.sqrt (((poissonExperiment n a) {x}).toReal *
        ((poissonExperiment n b) {x}).toReal) = ∏ i, h i (x i) := by
      intro x
      rw [hsing, hsing, ← Finset.prod_mul_distrib]
      rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg fun i _ => by positivity)
        (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.mul_self_sqrt (by positivity)]
    simp_rw [hx]
    have := tsum_prod_pi_real h (fun i m => Real.sqrt_nonneg _)
      (fun i => (poi_bc (α i) (β i) (hα i) (hβ i)).summable)
    rw [this.tsum_eq]
    exact Finset.prod_congr rfl fun i _ => (poi_bc (α i) (β i) (hα i) (hβ i)).tsum_eq
  rw [hBC, ← Real.exp_sum]
  have hS : ∑ i, (Real.sqrt (α i) - Real.sqrt (β i))^2 = n * ∑ i, (Real.sqrt (a i) - Real.sqrt (b i))^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α, β]
    rw [sqrt_rate n (a i) hn, sqrt_rate n (b i) hn, ← mul_sub, mul_pow, Real.sq_sqrt hn]
  have := Real.add_one_le_exp (∑ i, -(Real.sqrt (α i) - Real.sqrt (β i))^2/2)
  rw [← hS]
  have e : ∑ i, -(Real.sqrt (α i) - Real.sqrt (β i))^2/2 = -(∑ i, (Real.sqrt (α i) - Real.sqrt (β i))^2)/2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [e] at this ⊢
  linarith
