-- Prove2me | solution 1 for LCAntiConc.laplace_weighted_derivative_log
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:27:09.074148+00:00
-- url     : https://prove2.me/submissions/2b5d8e1f-e8c8-4635-8b6f-1b97001deea8

import Mathlib

section -- LaplaceDerivative


open Polynomial

namespace LCLaplace

noncomputable def weight (x : ℝ) : ℝ := Real.exp (-|x|)

@[simp] theorem weight_zero : weight 0 = 1 := by simp [weight]

@[simp] theorem weight_neg (x : ℝ) : weight (-x) = weight x := by simp [weight]

theorem weight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _

theorem weight_mul_le (x y : ℝ) : weight x * weight y ≤ weight (x + y) := by
  rw [weight, weight, weight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [abs_add_le x y]

/-- Pointwise form of the weighted uniform norm bound, with no completeness assumption. -/
def WeightedBound (R : Polynomial ℝ) (M : ℝ) : Prop :=
  ∀ x, |R.eval x| * weight x ≤ M

/-- Translation converts a derivative bound at zero into the entire weighted bound. -/
theorem derivative_global_iff_origin (n : ℕ) (K : ℝ) :
    (∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → WeightedBound R.derivative (K * M)) ↔
    (∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → |R.derivative.eval 0| ≤ K * M) := by
  constructor
  · intro global R hR M hM
    have h := global R hR M hM 0
    simpa using h
  · intro origin R hR M hM x
    let shifted := C (weight x) * R.comp (X + C x)
    have hdeg : shifted.natDegree ≤ n := by
      calc
        _ ≤ (C (weight x)).natDegree + (R.comp (X + C x)).natDegree :=
          natDegree_mul_le
        _ = (R.comp (X + C x)).natDegree := by simp
        _ ≤ R.natDegree * (X + C x).natDegree := natDegree_comp_le
        _ ≤ n := by simpa using hR
    have hbound : WeightedBound shifted M := by
      intro y
      have heval : shifted.eval y = weight x * R.eval (x + y) := by
        simp [shifted, eval_comp, add_comm]
      calc
        _ = |R.eval (x+y)| * (weight x * weight y) := by
          rw [heval, abs_mul, abs_of_pos (weight_pos x)]
          ring
        _ ≤ |R.eval (x+y)| * weight (x+y) :=
          mul_le_mul_of_nonneg_left (weight_mul_le x y) (abs_nonneg _)
        _ ≤ M := hM _
    have hderiv : shifted.derivative.eval 0 = weight x * R.derivative.eval x := by
      simp [shifted, derivative_mul, derivative_comp, eval_comp]
    have h := origin shifted hdeg M hbound
    rwa [hderiv, abs_mul, abs_of_pos (weight_pos x), mul_comm] at h

noncomputable def oddPart (R : Polynomial ℝ) : Polynomial ℝ :=
  C (1/2) * (R - R.comp (-X))

theorem oddPart_eval (R : Polynomial ℝ) (x : ℝ) :
    (oddPart R).eval x = (R.eval x - R.eval (-x)) / 2 := by
  simp [oddPart, eval_comp]
  ring

theorem oddPart_degree (R : Polynomial ℝ) : (oddPart R).natDegree ≤ R.natDegree := by
  have hcomp : (R.comp (-X)).natDegree ≤ R.natDegree := by
    calc
      _ ≤ R.natDegree * (-X : Polynomial ℝ).natDegree := natDegree_comp_le
      _ = _ := by simp
  calc
    _ ≤ (C (1/2) : Polynomial ℝ).natDegree + (R - R.comp (-X)).natDegree :=
      natDegree_mul_le
    _ = (R - R.comp (-X)).natDegree := by simp
    _ ≤ max R.natDegree (R.comp (-X)).natDegree := natDegree_sub_le _ _
    _ ≤ _ := max_le le_rfl hcomp

theorem oddPart_odd (R : Polynomial ℝ) (x : ℝ) :
    (oddPart R).eval (-x) = -(oddPart R).eval x := by
  rw [oddPart_eval, oddPart_eval, neg_neg]
  ring

theorem oddPart_bound (R : Polynomial ℝ) (M : ℝ) (hR : WeightedBound R M) :
    WeightedBound (oddPart R) M := by
  intro x
  have h₁ := hR x
  have h₂ := hR (-x)
  rw [weight_neg] at h₂
  have hs : |R.eval x - R.eval (-x)| ≤ |R.eval x| + |R.eval (-x)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (R.eval x) (-(R.eval (-x)))
  have h := mul_le_mul_of_nonneg_right hs (weight_pos x).le
  rw [add_mul] at h
  rw [oddPart_eval, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem oddPart_derivative_zero (R : Polynomial ℝ) :
    (oddPart R).derivative.eval 0 = R.derivative.eval 0 := by
  simp [oddPart, derivative_mul, derivative_comp, eval_comp]
  ring

/-- It suffices to prove the Laplace origin estimate for odd polynomials. -/
theorem derivative_global_of_odd_origin (n : ℕ) (K : ℝ)
    (origin : ∀ R : Polynomial ℝ, R.natDegree ≤ n →
      (∀ x, R.eval (-x) = - R.eval x) → ∀ M : ℝ,
      WeightedBound R M → |R.derivative.eval 0| ≤ K * M) :
    ∀ R : Polynomial ℝ, R.natDegree ≤ n → ∀ M : ℝ,
      WeightedBound R M → WeightedBound R.derivative (K * M) := by
  apply (derivative_global_iff_origin n K).mpr
  intro R hdeg M hbound
  have h := origin (oddPart R) ((oddPart_degree R).trans hdeg) (oddPart_odd R) M
    (oddPart_bound R M hbound)
  simpa only [oddPart_derivative_zero] using h

#print axioms derivative_global_of_odd_origin
end LCLaplace

end

section -- LaplaceCutoff


open Polynomial
open Polynomial.Chebyshev

namespace LCLaplace

noncomputable def cutoffArgument (L s : ℝ) : Polynomial ℝ :=
  C (1 + 2 * s^2 / (L^2 - s^2)) - C (2 / (L^2 - s^2)) * X^2

@[simp] theorem cutoffArgument_eval (L s x : ℝ) :
    (cutoffArgument L s).eval x = 1 + 2 * (s^2 - x^2) / (L^2 - s^2) := by
  simp [cutoffArgument]
  ring

theorem cutoffArgument_degree (L s : ℝ) : (cutoffArgument L s).natDegree ≤ 2 := by
  calc
    _ ≤ max (C (1 + 2 * s^2 / (L^2 - s^2)) : Polynomial ℝ).natDegree
          (C (2 / (L^2 - s^2)) * X^2 : Polynomial ℝ).natDegree := natDegree_sub_le _ _
    _ ≤ _ := by
      apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)

noncomputable def cutoffFactor (L : ℕ) (s : ℝ) : Polynomial ℝ :=
  let F := (T ℝ (2*(L : ℤ))).comp (cutoffArgument L s)
  C (F.eval 0)⁻¹ * F

theorem cutoffFactor_eval (L : ℕ) (s x : ℝ) :
    (cutoffFactor L s).eval x =
      ((T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0))⁻¹ *
        (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval x) := by
  simp only [cutoffFactor, eval_comp, eval_mul, eval_C]

theorem cutoffFactor_degree (L : ℕ) (s : ℝ) :
    (cutoffFactor L s).natDegree ≤ 4*L := by
  let F := (T ℝ (2*(L : ℤ))).comp (cutoffArgument L s)
  calc
    _ ≤ (C (F.eval 0)⁻¹).natDegree + F.natDegree := natDegree_mul_le
    _ = F.natDegree := by simp
    _ ≤ (T ℝ (2*(L : ℤ))).natDegree * (cutoffArgument L s).natDegree := natDegree_comp_le
    _ ≤ 4*L := by
      have hcast : (2*(L : ℤ)) = ((2*L : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, natDegree_T, Int.natAbs_natCast]
      calc
        _ ≤ 2*L*2 := Nat.mul_le_mul_left _ (cutoffArgument_degree _ _)
        _ = _ := by omega

theorem cutoff_denominator (L s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    0 < L^2 - s^2 := by
  nlinarith [mul_pos (sub_pos.mpr hsL) (show 0 < L+s by linarith)]

theorem cutoff_at_origin_exp_bound (L : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    Real.exp (2*s) / 2 ≤ (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0) := by
  let u : ℝ := ((L : ℝ)+s)/((L : ℝ)-s)
  have hL : (0 : ℝ) < L := hs.trans_lt hsL
  have hminus : 0 < (L : ℝ)-s := sub_pos.mpr hsL
  have hplus : 0 < (L : ℝ)+s := by linarith
  have hu : 0 < u := div_pos hplus hminus
  have earg : (cutoffArgument L s).eval 0 = Real.cosh (Real.log u) := by
    rw [cutoffArgument_eval, Real.cosh_eq, Real.exp_neg, Real.exp_log hu]
    dsimp [u]
    field_simp [hplus.ne', hminus.ne', (cutoff_denominator (L : ℝ) s hs hsL).ne']
    <;> ring
  have hlow : s/(L : ℝ) ≤ Real.log u := by
    apply le_trans ?_ (Real.one_sub_inv_le_log_of_pos hu)
    have hfrac : 1-u⁻¹ = 2*s/((L : ℝ)+s) := by
      dsimp [u]
      field_simp [hplus.ne',hminus.ne']
      <;> ring
    rw [hfrac]
    apply (div_le_div_iff₀ hL hplus).2
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsL.le)]
  have hlog : 2*s ≤ (2*(L : ℝ))*Real.log u := by
    have hsL' := (div_le_iff₀ hL).mp hlow
    nlinarith
  rw [earg, T_real_cosh, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Real.cosh_eq]
  have h := Real.exp_le_exp.mpr hlog
  linarith [Real.exp_pos (-(2*(L : ℝ)*Real.log u))]

theorem cutoffFactor_one (L : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsL : s < L) :
    (cutoffFactor L s).eval 0 = 1 := by
  have hp := cutoff_at_origin_exp_bound L s hs hsL
  have hn : ((T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0)) ≠ 0 := by
    exact (lt_of_lt_of_le (by positivity) hp).ne'
  rw [cutoffFactor_eval, inv_mul_cancel₀ hn]

theorem cutoffFactor_derivative_zero (L : ℕ) (s : ℝ) :
    (cutoffFactor L s).derivative.eval 0 = 0 := by
  simp [cutoffFactor, cutoffArgument, derivative_mul, derivative_comp, derivative_sub,
    derivative_pow, eval_comp]

theorem cutoffArgument_bounds {L s x : ℝ} (hs : 0 ≤ s) (hsL : s < L) (hx : |x| ≤ L) :
    -1 ≤ (cutoffArgument L s).eval x ∧
      (cutoffArgument L s).eval x ≤ (cutoffArgument L s).eval 0 := by
  have hden := cutoff_denominator L s hs hsL
  have hx2 : x^2 ≤ L^2 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    simpa only [← sq, sq_abs] using h
  simp only [cutoffArgument_eval, zero_pow (by decide : 2 ≠ 0), sub_zero]
  constructor
  · suffices -2 ≤ 2 * (s ^ 2 - x ^ 2) / (L ^ 2 - s ^ 2) by linarith
    apply (le_div_iff₀ hden).2
    linarith
  · have hquot : 2*(s^2-x^2)/(L^2-s^2) ≤ 2*s^2/(L^2-s^2) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hden.le
    linarith

theorem cutoffArgument_inside {L s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) (hxs : s ≤ |x|) :
    |(cutoffArgument L s).eval x| ≤ 1 := by
  have hden := cutoff_denominator L s hs hsL
  have hx2 : s^2 ≤ x^2 := by
    have h := mul_self_le_mul_self hs hxs
    simpa only [← sq, sq_abs] using h
  apply abs_le.mpr
  refine ⟨(cutoffArgument_bounds hs hsL hx).1, ?_⟩
  rw [cutoffArgument_eval]
  have h : 2*(s^2-x^2)/(L^2-s^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  linarith

theorem cutoffFactor_short {L : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) (hxs : s ≤ |x|) :
    |(cutoffFactor L s).eval x| ≤ 2*Real.exp (-2*s) := by
  let V := (T ℝ (2*(L : ℤ))).eval ((cutoffArgument L s).eval 0)
  have hV : Real.exp (2*s)/2 ≤ V := cutoff_at_origin_exp_bound L s hs hsL
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hb := abs_eval_T_real_le_one (2*(L : ℤ)) (cutoffArgument_inside hs hsL hx hxs)
  rw [cutoffFactor_eval]
  change |V⁻¹ * _| ≤ _
  rw [abs_mul, abs_inv, abs_of_pos hVp]
  calc
    _ ≤ V⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hVp.le)
    _ = V⁻¹ := mul_one _
    _ ≤ (Real.exp (2*s)/2)⁻¹ := inv_anti₀ (by positivity) hV
    _ = _ := by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf

theorem cutoffFactor_bounded {L : ℕ} {s x : ℝ} (hs : 0 ≤ s) (hsL : s < L)
    (hx : |x| ≤ L) :
    |(cutoffFactor L s).eval x| ≤ 1 := by
  let a := (cutoffArgument L s).eval x
  let b := (cutoffArgument L s).eval 0
  let V := (T ℝ (2*(L : ℤ))).eval b
  have bounds : -1 ≤ a ∧ a ≤ b := cutoffArgument_bounds hs hsL hx
  have hB : 1 ≤ b := by
    dsimp [b]
    rw [cutoffArgument_eval]
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
    have h : 0 ≤ 2*s^2 / ((L : ℝ)^2-s^2) :=
      div_nonneg (by positivity) (cutoff_denominator _ _ hs hsL).le
    linarith
  have hV : 1 ≤ V := one_le_eval_T_real _ hB
  have hVp : 0 < V := lt_of_lt_of_le zero_lt_one hV
  have hA : |(T ℝ (2*(L : ℤ))).eval a| ≤ V := by
    by_cases ha : a ≤ 1
    · exact (abs_eval_T_real_le_one _ (abs_le.mpr ⟨bounds.1,ha⟩)).trans hV
    · have hapos : 1 ≤ a := le_of_lt (lt_of_not_ge ha)
      rw [abs_of_nonneg ((one_le_eval_T_real (2*(L : ℤ)) hapos).trans' zero_le_one)]
      change (T ℝ (2*(L : ℤ))).eval a ≤ (T ℝ (2*(L : ℤ))).eval b
      rw [← Real.cosh_arcosh hapos, ← Real.cosh_arcosh hB, T_real_cosh, T_real_cosh]
      have hscale : 0 ≤ ((2*(L : ℤ) : ℤ) : ℝ) := by positivity
      have hleft := mul_nonneg hscale (Real.arcosh_nonneg hapos)
      have hright := mul_nonneg hscale (Real.arcosh_nonneg hB)
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg hleft, abs_of_nonneg hright]
      exact mul_le_mul_of_nonneg_left
        ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr bounds.2) hscale
  rw [cutoffFactor_eval]
  change |V⁻¹ * _| ≤ _
  rw [abs_mul, abs_inv, abs_of_pos hVp]
  exact (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hVp.le)).trans_eq
    (inv_mul_cancel₀ hVp.ne')

#print axioms cutoffFactor_short
#print axioms cutoffFactor_bounded
#print axioms cutoffFactor_derivative_zero
end LCLaplace

end

section -- LaplaceDyadic


open Polynomial
open scoped BigOperators

namespace LCLaplace

theorem dyadic_cover (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 1 ≤ y)
    (hle : y ≤ (2 : ℝ)^k) :
    ∃ j : ℕ, j < k ∧ (2 : ℝ)^j ≤ y ∧ y ≤ 2*(2 : ℝ)^j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : y ≤ (2 : ℝ)^k
    · by_cases hk' : 0 < k
      · obtain ⟨j, hj, h₁, h₂⟩ := ih hk' h
        exact ⟨j, by omega, h₁, h₂⟩
      · have : k = 0 := by omega
        subst k
        exact ⟨0, Nat.zero_lt_one, by simpa using hy, by simp_all⟩
    · refine ⟨k, by omega, le_of_lt (lt_of_not_ge h), ?_⟩
      simpa only [pow_succ, mul_comm] using hle

noncomputable def dyadicCutoff (k : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range k, cutoffFactor (2^k) ((2 : ℝ)^j)

theorem dyadicCutoff_degree (k : ℕ) : (dyadicCutoff k).natDegree ≤ 4 * 2^k * k := by
  unfold dyadicCutoff
  calc
    _ ≤ ∑ j ∈ Finset.range k, (cutoffFactor (2^k) ((2:ℝ)^j)).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, 4*2^k := Finset.sum_le_sum (fun _ _ => cutoffFactor_degree _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem dyadic_scale_less {j k : ℕ} (hj : j < k) :
    (2 : ℝ)^j < ((2^k : ℕ) : ℝ) := by
  push_cast
  gcongr
  norm_num

theorem dyadicCutoff_one (k : ℕ) : (dyadicCutoff k).eval 0 = 1 := by
  unfold dyadicCutoff
  rw [eval_prod]
  refine Finset.prod_eq_one (fun j hj => ?_)
  exact cutoffFactor_one _ _ (by positivity) (dyadic_scale_less (Finset.mem_range.mp hj))

theorem dyadicCutoff_even (k : ℕ) (x : ℝ) : (dyadicCutoff k).eval (-x) = (dyadicCutoff k).eval x := by
  simp only [dyadicCutoff, eval_prod, cutoffFactor_eval, cutoffArgument_eval, neg_sq]

theorem eval_derivative_zero_of_even (P : Polynomial ℝ)
    (heven : ∀ x, P.eval (-x) = P.eval x) : P.derivative.eval 0 = 0 := by
  have eq : P.comp (-X) = P := by
    apply Polynomial.funext
    intro x
    simpa [eval_comp] using heven x
  have hd := congrArg (fun Q : Polynomial ℝ => Q.derivative.eval 0) eq
  simp [derivative_comp, eval_comp] at hd
  linarith

theorem dyadicCutoff_derivative_zero (k : ℕ) : (dyadicCutoff k).derivative.eval 0 = 0 :=
  eval_derivative_zero_of_even _ (dyadicCutoff_even k)

/-- Normalized even cutoff with uniform Laplace decay on a bounded interval. -/
theorem dyadicCutoff_decay {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : |x| ≤ ((2^k : ℕ) : ℝ)) :
    |(dyadicCutoff k).eval x| ≤ 3*Real.exp (-|x|) := by
  let f := fun j => |(cutoffFactor (2^k) ((2:ℝ)^j)).eval x|
  have heq : |(dyadicCutoff k).eval x| = ∏ j ∈ Finset.range k, f j := by
    simp only [dyadicCutoff, eval_prod, Finset.abs_prod, f]
  have hf0 : ∀ j ∈ Finset.range k, 0 ≤ f j := fun _ _ => abs_nonneg _
  have hf1 (j : ℕ) (hj : j ∈ Finset.range k) : f j ≤ 1 :=
    cutoffFactor_bounded (by positivity) (dyadic_scale_less (Finset.mem_range.mp hj)) hx
  rw [heq]
  by_cases hx1 : 1 ≤ |x|
  · have hxr : |x| ≤ (2 : ℝ)^k := by simpa using hx
    obtain ⟨j,hj,lo,up⟩ := dyadic_cover k hk |x| hx1 hxr
    have hm : j ∈ Finset.range k := Finset.mem_range.mpr hj
    calc
      _ ≤ ∏ i ∈ ({j} : Finset ℕ), f i :=
        Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr hm) hf0
          (fun i hi _ => hf1 i hi)
      _ = f j := Finset.prod_singleton _ _
      _ ≤ 2*Real.exp (-2*(2:ℝ)^j) :=
        cutoffFactor_short (by positivity) (dyadic_scale_less hj) hx lo
      _ ≤ 2*Real.exp (-|x|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by gcongr; norm_num
  · have hxlo : |x| ≤ 1 := le_of_lt (lt_of_not_ge hx1)
    have he : Real.exp |x| ≤ 3 := (Real.exp_le_exp.mpr hxlo).trans Real.exp_one_lt_three.le
    calc
      _ ≤ 1 := Finset.prod_le_one hf0 hf1
      _ ≤ _ := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        apply (le_div_iff₀ (Real.exp_pos _)).mpr
        simpa using he

#print axioms dyadicCutoff_degree
#print axioms dyadicCutoff_decay
#print axioms dyadicCutoff_derivative_zero
end LCLaplace

end

section -- LaplaceRate


open Polynomial

namespace LCLaplace

/-- A universal constant for the degree-logarithmic Laplace weighted derivative estimate. -/
noncomputable def derivativeConstant : ℝ := 108 * Real.exp 1 / Real.log 2

theorem derivativeConstant_pos : 0 < derivativeConstant := by
  unfold derivativeConstant
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem derivativeConstant_one_le : 1 ≤ derivativeConstant := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [derivativeConstant, le_div_iff₀ hlog, one_mul]
  linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
    Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]

private theorem dyadic_log_bound (N : ℕ) (hN : 2 ≤ N) :
    (((2*N).log2+1 : ℕ) : ℝ) ≤ 3 * Real.log ((N:ℝ)+2) / Real.log 2 := by
  have hnp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set m := 2*N with hm
  have hpowN : 2^m.log2 ≤ m := Nat.log2_self_le (by omega)
  have hpowR : (2 : ℝ)^m.log2 ≤ (m:ℝ) := by exact_mod_cast hpowN
  have hpowlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, hm, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hnp.ne'] at hpowlog
  have hlogN := Real.log_le_log hnp (by linarith : (N:ℝ) ≤ (N:ℝ)+2)
  have hlog2 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith : (2:ℝ) ≤ (N:ℝ)+2)
  have hlog2p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply (le_div_iff₀ hlog2p).mpr
  change ((m.log2 + 1 : ℕ) : ℝ) * Real.log 2 ≤ _
  push_cast
  nlinarith

/-- The dyadic cutoff converts any linear-degree center estimate with the stated constant into
the unit Laplace weighted derivative bound. -/
theorem derivative_log_of_center
    (center : ∀ (n : ℕ) (P : Polynomial ℝ), P.natDegree ≤ n →
      ∀ R M : ℝ, 0 < R → 0 ≤ M → (∀ x, |x| ≤ R → |P.eval x| ≤ M) →
      |P.derivative.eval 0| ≤ (2*Real.exp 1) * ((n:ℝ)+1)/R * M)
    (N : ℕ) (hN : 2 ≤ N) (R : Polynomial ℝ) (hR : R.natDegree ≤ 2*N)
    (M : ℝ) (hM : WeightedBound R M) :
    WeightedBound R.derivative (derivativeConstant * Real.log ((N:ℝ)+2) * M) := by
  apply (derivative_global_iff_origin (2*N) (derivativeConstant * Real.log ((N:ℝ)+2))).mpr ?_
    R hR M hM
  clear R hR M hM
  intro P hdeg M hbound
  let k := (2*N).log2+1
  let L : ℕ := 2^k
  let n := L*(1+4*k)
  let D := dyadicCutoff k
  let S := P*D
  have hk : 0 < k := by dsimp [k]; omega
  have hL : 0 < L := by dsimp [L]; positivity
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  have hLbound : 2*N ≤ L := Nat.lt_log2_self.le
  have hSdeg : S.natDegree ≤ n := by
    have hD : D.natDegree ≤ 4*L*k := dyadicCutoff_degree k
    calc
      _ ≤ P.natDegree + D.natDegree := natDegree_mul_le
      _ ≤ L + 4*L*k := Nat.add_le_add (hdeg.trans hLbound) hD
      _ = n := by dsimp [n]; ring
  have hS (x : ℝ) (hx : |x| ≤ (L:ℝ)) : |S.eval x| ≤ 3*M := by
    rw [show S.eval x = P.eval x * D.eval x by simp [S], abs_mul]
    calc
      _ ≤ |P.eval x| * (3*weight x) :=
        mul_le_mul_of_nonneg_left (dyadicCutoff_decay hk hx) (abs_nonneg _)
      _ = 3 * (|P.eval x| * weight x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound x) (by norm_num)
  have hM : 0 ≤ M := by
    have h := hbound 0
    rw [weight_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hSd : S.derivative.eval 0 = P.derivative.eval 0 := by
    simp [S, D, derivative_mul, dyadicCutoff_one, dyadicCutoff_derivative_zero]
  have h := center n S hSdeg L (3*M) hLp (by positivity) hS
  rw [hSd] at h
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hLR : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hrate : ((n:ℝ)+1)/(L:ℝ) ≤ 6*(k:ℝ) := by
    apply (div_le_iff₀ hLp).2
    dsimp [n]
    push_cast
    have hc := mul_nonneg (show 0 ≤ (L:ℝ)-1 by linarith) (show 0 ≤ 2*(k:ℝ)-1 by linarith)
    nlinarith
  have hklog : (k:ℝ) ≤ 3 * Real.log ((N:ℝ)+2) / Real.log 2 := dyadic_log_bound N hN
  calc
    _ ≤ (2*Real.exp 1) * (((n:ℝ)+1)/(L:ℝ)) * (3*M) := h.trans_eq (by ring)
    _ ≤ (2*Real.exp 1) * (6*(k:ℝ)) * (3*M) := by gcongr
    _ ≤ (2*Real.exp 1) * (6*(3*Real.log ((N:ℝ)+2)/Real.log 2)) * (3*M) := by gcongr
    _ = _ := by unfold derivativeConstant; ring

#print axioms derivative_log_of_center
end LCLaplace

end

section -- CenterBernstein


open Polynomial
open scoped BigOperators

namespace LCLaplace

private noncomputable def joukowski (z : ℂ) : ℂ := (z + z⁻¹)/2

private noncomputable def liftPolynomial (n : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  P.sum fun i a => C (a / (2 : ℂ)^i) * X^(n-i) * (X^2+1)^i

private theorem eval_liftPolynomial (n : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    {z : ℂ} (hz : z ≠ 0) :
    (liftPolynomial n P).eval z = z^n * P.eval (joukowski z) := by
  have hj : z * joukowski z = (z^2+1)/2 := by
    unfold joukowski
    field_simp [hz]
    <;> ring
  rw [liftPolynomial, eval_sum, eval_eq_sum]
  unfold Polynomial.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hdeg
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  calc
    _ = P.coeff i * (z^(n-i) * ((z^2+1)/2)^i) := by rw [div_pow]; ring
    _ = P.coeff i * (z^(n-i) * (z^i * (joukowski z)^i)) := by rw [← hj, mul_pow]
    _ = _ := by
      rw [← mul_assoc (z^(n-i)), ← pow_add, Nat.sub_add_cancel hin]
      ring

private theorem joukowski_of_unit {z : ℂ} (hz : ‖z‖ = 1) :
    joukowski z = (z.re : ℂ) := by
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [joukowski, hinv, ← Complex.re_eq_add_conj]

private theorem liftPolynomial_ball_bound (n : ℕ) (P : Polynomial ℂ)
    (hdeg : P.natDegree ≤ n) (M : ℝ)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖P.eval (x : ℂ)‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(liftPolynomial n P).eval z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0 : ℂ) 1) Metric.isBounded_ball (liftPolynomial n P).differentiable.diffContOnCl
  · intro w hw
    have hw' : ‖w‖ = 1 := by
      rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hw
      simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hne : w ≠ 0 := by intro h; simp [h] at hw'
    rw [eval_liftPolynomial n P hdeg hne, norm_mul, norm_pow, hw', one_pow, one_mul,
      joukowski_of_unit hw']
    exact hb w.re ((Complex.abs_re_le_norm w).trans hw'.le)
  · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

private theorem joukowski_eq_inv (z : ℂ) : joukowski z⁻¹ = joukowski z := by
  simp [joukowski, add_comm]

private theorem joukowski_ball_bound (n : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    (M : ℝ) (hb : ∀ x : ℝ, |x| ≤ 1 → ‖P.eval (x : ℂ)‖ ≤ M)
    {u : ℂ} (hu : u ≠ 0) (hu' : ‖u‖ ≤ 1) :
    ‖P.eval (joukowski u)‖ ≤ M * (‖u‖⁻¹)^n := by
  have h := liftPolynomial_ball_bound n P hdeg M hb hu'
  rw [eval_liftPolynomial n P hdeg hu, norm_mul, norm_pow] at h
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < ‖u‖^n)).mpr (by simpa [mul_comm] using h)

private theorem center_ball_lower {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1/2) {z : ℂ}
    (hz : z ∈ Metric.closedBall Complex.I ε) : 1-ε ≤ ‖z‖ := by
  have hd : ‖z-Complex.I‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hinv := norm_sub_le Complex.I z
  have hI : (1:ℝ) ≤ ‖z‖ + ‖z-Complex.I‖ := by
    calc
      _ = ‖Complex.I‖ := Complex.norm_I.symm
      _ = ‖z + (Complex.I-z)‖ := by congr 1; ring
      _ ≤ ‖z‖ + ‖Complex.I-z‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  linarith

private theorem center_ball_upper {ε : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall Complex.I ε) : ‖z‖ ≤ 1+ε := by
  have hd : ‖z-Complex.I‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  calc
    _ = ‖Complex.I + (z-Complex.I)‖ := by congr 1; ring
    _ ≤ ‖Complex.I‖ + ‖z-Complex.I‖ := norm_add_le _ _
    _ ≤ _ := by simpa [Complex.norm_I] using add_le_add_left hd (1:ℝ)

private theorem joukowski_at_I : joukowski Complex.I = 0 := by
  simp [joukowski, Complex.inv_I]

private theorem joukowski_derivative_at_I : HasDerivAt joukowski 1 Complex.I := by
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  have h := ((hasDerivAt_id Complex.I).add ((hasDerivAt_id Complex.I).inv hi)).div_const (2:ℂ)
  have hv : (1 + -(1:ℂ)/(Complex.I^2))/2 = 1 := by
    simp [Complex.I_sq]
  rw [← hv]
  exact h

/-- A linear degree bound at the center of the unit interval.
The proof applies maximum modulus after the Joukowski transform and then Cauchy's estimate. -/
theorem derivative_unit_interval (n : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ M) :
    |P.derivative.eval 0| ≤ 2*Real.exp 1*(n+1)*M := by
  let Q := P.map Complex.ofRealHom
  have hQ : Q.natDegree ≤ n := natDegree_map_le.trans hdeg
  have hQb (x : ℝ) (hx : |x| ≤ 1) : ‖Q.eval (x : ℂ)‖ ≤ M := by
    have he : Q.eval (x:ℂ) = Complex.ofReal (P.eval x) :=
      eval_map_apply Complex.ofRealHom (p := P) x
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hb x hx
  let ε : ℝ := 1/(2*((n:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hhalf : ε ≤ 1/2 := by
    dsimp [ε]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith
  have hne {z : ℂ} (hz : z ∈ Metric.closedBall Complex.I ε) : z ≠ 0 := by
    have h := center_ball_lower hε hhalf hz
    intro heq
    rw [heq, norm_zero] at h
    linarith
  have hdiff : DiffContOnCl ℂ (fun z => Q.eval (joukowski z)) (Metric.ball Complex.I ε) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball Complex.I hε.ne']
    intro z hz
    have hd : DifferentiableAt ℂ joukowski z := by
      unfold joukowski
      fun_prop (disch := exact hne hz)
    exact (Q.differentiableAt.comp z hd).differentiableWithinAt
  have hpow : (1+2*ε)^n ≤ Real.exp 1 := by
    have he := (Real.add_one_le_exp (2*ε))
    calc
      _ ≤ (Real.exp (2*ε))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = Real.exp ((n:ℝ)*(2*ε)) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have heq : 2*ε = 1/((n:ℝ)+1) := by
          dsimp [ε]
          field_simp
        rw [heq, mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
        linarith
  have hCircle (z : ℂ) (hz : z ∈ Metric.sphere Complex.I ε) :
      ‖Q.eval (joukowski z)‖ ≤ M * Real.exp 1 := by
    have hz' := Metric.sphere_subset_closedBall hz
    have hz0 := hne hz'
    have hlo := center_ball_lower hε hhalf hz'
    have hhi := center_ball_upper hz'
    have hchoose : ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ ‖u‖⁻¹ ≤ 1+2*ε ∧
        joukowski u = joukowski z := by
      by_cases hzle : ‖z‖ ≤ 1
      · refine ⟨z,hz0,hzle,?_,rfl⟩
        apply (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz0)).mpr
        have hprod := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1+2*ε by positivity)
        nlinarith [mul_nonneg hε.le (show 0 ≤ 1-2*ε by linarith)]
      · refine ⟨z⁻¹, inv_ne_zero hz0,?_,?_,joukowski_eq_inv z⟩
        · rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz0)]
          exact le_of_not_ge hzle
        · rw [norm_inv, inv_inv]
          linarith
    obtain ⟨u,hu0,hu1,hu2,hj⟩ := hchoose
    rw [← hj]
    exact (joukowski_ball_bound n Q hQ M hQb hu0 hu1).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hu2 n).trans hpow) hM)
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε hdiff hCircle
  have hd := (Q.hasDerivAt (joukowski Complex.I)).comp Complex.I joukowski_derivative_at_I
  rw [mul_one, joukowski_at_I] at hd
  rw [show deriv (fun z => Q.eval (joukowski z)) Complex.I =
    Q.derivative.eval 0 from hd.deriv] at hC
  have hQr : ‖Q.derivative.eval 0‖ = |P.derivative.eval 0| := by
    have hh : Q.derivative.eval 0 = ((P.derivative.eval 0 : ℝ) : ℂ) := by
      change (P.map Complex.ofRealHom).derivative.eval (Complex.ofRealHom 0) =
        Complex.ofRealHom (P.derivative.eval 0)
      rw [derivative_map, eval_map_apply]
    rw [hh, Complex.norm_real, Real.norm_eq_abs]
  rw [hQr] at hC
  calc
    _ ≤ M * Real.exp 1 / ε := hC
    _ = _ := by
      dsimp [ε]
      rw [div_div_eq_mul_div, div_one]
      ring

/-- Rescale the center estimate to an arbitrary positive radius. -/
theorem derivative_bounded_interval (n : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ n)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hb : ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ M) :
    |P.derivative.eval 0| ≤ (2*Real.exp 1) * ((n:ℝ)+1)/R * M := by
  let Q := P.comp (C R * X)
  have hq : Q.natDegree ≤ n := by
    have hb : (C R * X : Polynomial ℝ).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hb).trans (by simpa using hdeg))
  have h1 (x : ℝ) (hx : |x| ≤ 1) : |Q.eval x| ≤ M := by
    have hxr : |R*x| ≤ R := by rw [abs_mul, abs_of_pos hR]; nlinarith
    simpa [Q, eval_comp] using hb (R*x) hxr
  have hd : Q.derivative.eval 0 = P.derivative.eval 0 * R := by
    simp [Q, derivative_comp, derivative_mul, eval_comp]
    ring
  have h := derivative_unit_interval n Q hq M hM h1
  rw [hd, abs_mul, abs_of_pos hR] at h
  have h' := (le_div_iff₀ hR).mpr h
  calc
    _ ≤ (2 * Real.exp 1 * ((n:ℝ) + 1) * M)/R := h'
    _ = _ := by ring

#print axioms derivative_unit_interval
#print axioms derivative_bounded_interval
end LCLaplace

end

section -- LaplaceDerivativeFinal


open Polynomial

namespace LCLaplace

/-- Unit Laplace weighted Markov bound in the precise form used in Lemma 4.11. -/
theorem weighted_derivative_log (N : ℕ) (hN : 2 ≤ N)
    (R : Polynomial ℝ) (hR : R.natDegree ≤ 2*N) (M : ℝ)
    (hM : ∀ t, |R.eval t| * Real.exp (-|t|) ≤ M) (t : ℝ) :
    |R.derivative.eval t| * Real.exp (-|t|) ≤
      derivativeConstant * Real.log ((N:ℝ)+2) * M :=
  derivative_log_of_center derivative_bounded_interval N hN R hR M hM t

#print axioms weighted_derivative_log
end LCLaplace

end

section -- DerivativeProblemSolution


namespace LCLaplace

theorem derivative_problem_solution :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ 2 * N →
      ∀ M : ℝ, (∀ x : ℝ, |R.eval x| * Real.exp (-|x|) ≤ M) →
      ∀ t : ℝ, |R.derivative.eval t| * Real.exp (-|t|) ≤
        D * Real.log ((N : ℝ) + 2) * M :=
  ⟨derivativeConstant, derivativeConstant_one_le, weighted_derivative_log⟩

end LCLaplace

end

theorem solution : type_of% @LCLaplace.derivative_problem_solution := @LCLaplace.derivative_problem_solution
