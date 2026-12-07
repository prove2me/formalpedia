-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.midpoint_chain_second_derivative
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T17:16:12.246382+00:00
-- url     : https://prove2.me/submissions/45e1c843-31f4-48e9-95a3-af41534352e0

import Mathlib
open MeasureTheory Filter Set
set_option autoImplicit false
private theorem midpoint_cell (f df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : ∀ x, HasDerivAt df (ddf x) x)
    (hdd : Continuous ddf) (a h : ℝ) (hh : 0 ≤ h) :
    |h*f (a+h/2) - (∫ x in a..a+h, f x)| ≤
      h^2 * ∫ x in a..a+h, |ddf x| := by
  let c := a+h/2
  let B := ∫ x in a..a+h, |ddf x|
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ a+h := by dsimp [c]; linarith
  have hab : a ≤ a+h := hac.trans hcb
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cd : Continuous df := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _
  have sublen (x : ℝ) (hx : x ∈ Icc a (a+h)) : |x-c| ≤ h := by
    rw [abs_le]
    constructor <;> dsimp [c] at * <;> linarith [hx.1, hx.2]
  have subinterval (x y : ℝ) (hx : x ∈ Icc a (a+h)) (hy : y ∈ Icc a (a+h)) :
      uIoc x y ⊆ uIoc a (a+h) := by
    rw [uIoc, uIoc_of_le hab]
    exact Ioc_subset_Ioc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have derivative_sub (x : ℝ) (hx : x ∈ Icc a (a+h)) : ‖df x-df c‖ ≤ B := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
      (fun z _ => hd z) (hdd.intervalIntegrable c x)
    rw [← H]
    apply intervalIntegral.norm_integral_le_abs_integral_norm.trans
    have hs := intervalIntegral.abs_integral_mono_interval (μ := volume)
      (subinterval c x ⟨hac,hcb⟩ hx)
      (Eventually.of_forall (fun t => abs_nonneg (ddf t)))
      (hdd.abs.intervalIntegrable a (a+h))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hB, B] using hs
  let R (x : ℝ) := f x - (f c+df c*(x-c))
  let F (x : ℝ) := df x-df c
  have cr : Continuous R := by dsimp [R]; fun_prop
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hR (x : ℝ) : HasDerivAt R (F x) x := by
    simpa only [R,F,mul_one,Pi.sub_def,id_eq] using (hf x).sub
      (((hasDerivAt_id x).sub_const c).const_mul (df c) |>.const_add (f c))
  have hrest (x : ℝ) (hx : x ∈ Icc a (a+h)) : ‖R x‖ ≤ B*h := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := x)
      (fun z _ => hR z) (hF.intervalIntegrable c x)
    have hRc : R c = 0 := by simp [R]
    rw [hRc, sub_zero] at H
    rw [← H]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (C := B) (Eventually.of_forall ?_) |>.trans ?_
    · intro z hz
      have hz' := subinterval c x ⟨hac,hcb⟩ hx hz
      rw [uIoc_of_le hab] at hz'
      exact derivative_sub z ⟨hz'.1.le,hz'.2⟩
    · exact mul_le_mul_of_nonneg_left (sublen x hx) hB
  have htot : ‖∫ x in a..a+h, R x‖ ≤ (B*h)*h := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const_ae (f := R) (a := a)
      (b := a+h) (C := B*h) (Eventually.of_forall fun z hz => by
        rw [uIoc_of_le hab] at hz
        exact hrest z ⟨hz.1.le,hz.2⟩)
    simpa only [add_sub_cancel_left, abs_of_nonneg hh] using H
  have hi (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable g volume a (a+h) := hg.intervalIntegrable _ _
  have hx : IntervalIntegrable (fun x : ℝ => x) volume a (a+h) :=
    hi _ continuous_id
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume a (a+h) :=
    hi _ continuous_const
  have hshift : IntervalIntegrable (fun x : ℝ => x-c) volume a (a+h) :=
    hi _ (by fun_prop)
  have hm : IntervalIntegrable (fun x : ℝ => df c*(x-c)) volume a (a+h) :=
    hi _ (by fun_prop)
  have hline : IntervalIntegrable (fun x : ℝ => f c+df c*(x-c)) volume a (a+h) :=
    hi _ (by fun_prop)
  have hlin : (∫ x in a..a+h, (f c+df c*(x-c))) = h*f c := by
    rw [intervalIntegral.integral_add (hi (fun _ : ℝ => f c) continuous_const) hm,
      intervalIntegral.integral_const_mul (df c) (fun x : ℝ => x-c),
      intervalIntegral.integral_sub hx hc]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [c]
    ring
  have herr : (∫ x in a..a+h, R x) = (∫ x in a..a+h, f x) - h*f c := by
    unfold R
    rw [intervalIntegral.integral_sub (hi f cf) hline, hlin]
  rw [herr, Real.norm_eq_abs, abs_sub_comm] at htot
  change _ ≤ h^2*B
  exact htot.trans_eq (by ring)
theorem solution
    (f df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : ∀ x, HasDerivAt df (ddf x) x)
    (hdd : Continuous ddf) (a h : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    |h*(∑ j ∈ Finset.range m, f (a+(j:ℝ)*h+h/2)) -
        (∫ x in a..a+(m:ℝ)*h, f x)| ≤
      h^2 * ∫ x in a..a+(m:ℝ)*h, |ddf x| := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  induction m with
  | zero => simp
  | succ m ih =>
      have hnext (v : ℝ → ℝ) (cv : Continuous v) :
          (∫ x in a..a+(m:ℝ)*h, v x) +
            (∫ x in a+(m:ℝ)*h..a+(m:ℝ)*h+h, v x) =
              ∫ x in a..a+(m:ℝ)*h+h, v x :=
        intervalIntegral.integral_add_adjacent_intervals
          (cv.intervalIntegrable _ _) (cv.intervalIntegrable _ _)
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        ← hnext f cf, ← hnext (fun x => |ddf x|) hdd.abs, mul_add, mul_add]
      rw [show h * (∑ j ∈ Finset.range m, f (a+(j:ℝ)*h+h/2)) +
          h*f (a+(m:ℝ)*h+h/2) -
            ((∫ x in a..a+(m:ℝ)*h, f x)+(∫ x in a+(m:ℝ)*h..a+(m:ℝ)*h+h, f x)) =
          (h * (∑ j ∈ Finset.range m, f (a+(j:ℝ)*h+h/2)) -
            (∫ x in a..a+(m:ℝ)*h, f x)) +
            (h*f (a+(m:ℝ)*h+h/2) - (∫ x in a+(m:ℝ)*h..a+(m:ℝ)*h+h, f x)) by ring]
      exact (abs_add_le ..).trans (add_le_add ih (midpoint_cell f df ddf hf hd hdd _ h hh))
