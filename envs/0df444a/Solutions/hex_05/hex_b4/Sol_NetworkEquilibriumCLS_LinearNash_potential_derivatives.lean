-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.potential_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:41:54.805082+00:00
-- url     : https://prove2.me/submissions/148c5595-ce03-4eb4-8710-80c7c2af421b

import Mathlib
import Definitions.hex_56.hex_ef.Def_NetworkEquilibriumCLS_LinearNash_Potential

open Finset

namespace PDAux
open NetworkEquilibriumCLS.LinearNash

theorem pairsum {n : ℕ} (w : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    ∑ q, ∑ r ∈ univ.filter (q < ·), w q r * (a q * b r + b q * a r) =
      ∑ q, a q * ∑ r ∈ univ.filter (· ≠ q), (if q < r then w q r else w r q) * b r := by
  simp only [Finset.sum_filter, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ q, ∑ r, (if q < r then w q r * (b q * a r) else 0) =
      ∑ q, ∑ r, (if r < q then w r q * (b r * a q) else 0) := Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases lt_trichotomy q r with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]; ring
  · subst h; simp
  · simp [h, h.ne, not_lt.2 h.le]; ring

theorem bv_hasDeriv {n : ℕ} (h : BooleanPolynomial n) (a : ℝ → Fin n → ℝ) (a' : Fin n → ℝ)
    (t0 : ℝ) (ha : ∀ q, HasDerivAt (fun t => a t q) (a' q) t0) :
    HasDerivAt (fun t => booleanValue h (a t))
      (∑ q, a' q * booleanGradient h (a t0) q) t0 := by
  unfold booleanValue
  have H1 : HasDerivAt (fun t => ∑ q, (h.beta q : ℝ) * a t q) (∑ q, (h.beta q : ℝ) * a' q) t0 :=
    HasDerivAt.fun_sum (fun q _ => (ha q).const_mul _)
  have H2 : HasDerivAt (fun t => ∑ q, ∑ r ∈ univ.filter (q < ·), (h.weight q r : ℝ) * a t q * a t r)
      (∑ q, ∑ r ∈ univ.filter (q < ·), (h.weight q r : ℝ) * (a' q * a t0 r + a t0 q * a' r)) t0 := by
    refine HasDerivAt.fun_sum (fun q _ => HasDerivAt.fun_sum (fun r _ => ?_))
    exact (((ha q).const_mul (h.weight q r : ℝ)).mul (ha r)).congr_deriv (by ring)
  refine (H1.add H2).congr_deriv ?_
  rw [pairsum (fun q r => (h.weight q r : ℝ)) a' (a t0)]
  unfold booleanGradient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_add]
  congr 1
  · ring


theorem sum_ne_eq {m : ℕ} (f : Fin m → ℝ) (i : Fin m) :
    ∑ j ∈ univ.filter (· ≠ i), f j = ∑ j, f j - f i := by
  rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ i)]

theorem cc_hasDeriv {m : ℕ} (p : Quadratic m) (x y : ℝ → Fin m → ℝ) (x' y' : Fin m → ℝ)
    (t0 : ℝ) (hx : ∀ i, HasDerivAt (fun t => x t i) (x' i) t0)
    (hy : ∀ i, HasDerivAt (fun t => y t i) (y' i) t0) :
    HasDerivAt (fun t => correctedCopy p (x t) (y t))
      (∑ i, (x' i * (sourceGradient p (fun j => (x t0 j + y t0 j) / 2) i +
          (1 - (p.Q i i : ℝ) / 2) * (x t0 i - y t0 i) - ∑ j, (x t0 j - y t0 j)) +
        y' i * (sourceGradient p (fun j => (x t0 j + y t0 j) / 2) i -
          (1 - (p.Q i i : ℝ) / 2) * (x t0 i - y t0 i) + ∑ j, (x t0 j - y t0 j)))) t0 := by
  unfold correctedCopy twoCopy
  have H1 : HasDerivAt (fun t => ∑ i, (p.Q i i : ℝ) * x t i * y t i)
      (∑ i, (p.Q i i : ℝ) * (x' i * y t0 i + x t0 i * y' i)) t0 :=
    HasDerivAt.fun_sum (fun i _ => (((hx i).const_mul (p.Q i i : ℝ)).mul (hy i)).congr_deriv (by ring))
  have H2 : HasDerivAt (fun t => ∑ i, ∑ j ∈ univ.filter (i < ·),
        (p.Q i j : ℝ) * (x t i + y t i) * (x t j + y t j))
      (∑ i, ∑ j ∈ univ.filter (i < ·), (p.Q i j : ℝ) *
        ((x' i + y' i) * (x t0 j + y t0 j) + (x t0 i + y t0 i) * (x' j + y' j))) t0 :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ =>
      ((((hx i).add (hy i)).const_mul (p.Q i j : ℝ)).mul ((hx j).add (hy j))).congr_deriv (by simp only [Pi.add_apply]; ring)))
  have H3 : HasDerivAt (fun t => ∑ i, (p.c i : ℝ) * (x t i + y t i))
      (∑ i, (p.c i : ℝ) * (x' i + y' i)) t0 :=
    HasDerivAt.fun_sum (fun i _ => ((hx i).add (hy i)).const_mul _)
  have H4 : HasDerivAt (fun t => ∑ i, ∑ j ∈ univ.filter (i < ·), (x t i - y t i) * (x t j - y t j))
      (∑ i, ∑ j ∈ univ.filter (i < ·), (1:ℝ) *
        ((x' i - y' i) * (x t0 j - y t0 j) + (x t0 i - y t0 i) * (x' j - y' j))) t0 :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ =>
      (((hx i).sub (hy i)).mul ((hx j).sub (hy j))).congr_deriv (by simp only [Pi.sub_apply]; ring)))
  refine (((H1.add (H2.div_const 2)).add H3).sub H4).congr_deriv ?_
  rw [pairsum (fun i j => (p.Q i j : ℝ)) (fun i => x' i + y' i) (fun j => x t0 j + y t0 j),
    pairsum (fun _ _ => (1:ℝ)) (fun i => x' i - y' i) (fun j => x t0 j - y t0 j)]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ j, (if i < j then (p.Q i j : ℝ) else (p.Q j i : ℝ)) = p.Q i j := by
    intro j; split_ifs
    · rfl
    · rw [p.symmetric]
  simp only [hs, ite_self, one_mul, sum_ne_eq]
  unfold sourceGradient
  have e : ∑ j, (p.Q i j : ℝ) * ((x t0 j + y t0 j) / 2) = (∑ j, (p.Q i j : ℝ) * (x t0 j + y t0 j)) / 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  ring


theorem pot_hasDeriv {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n)
    (u : ℝ → Coordinate m n → ℝ) (u' : Coordinate m n → ℝ) (t0 : ℝ)
    (hu : ∀ a, HasDerivAt (fun t => u t a) (u' a) t0) :
    HasDerivAt (fun t => potential p h (u t))
      (∑ q, ((u' (sIndex q) + u' (tIndex q)) / 2 - tau m h * ∑ j, (u' (xIndex q j) - u' (yIndex q j))) *
          booleanGradient h (shiftedB h (u t0)) q +
        ∑ q, ((tau m h)^2 / 4 *
          (∑ i, (u' (xIndex q i) * (sourceGradient p (averageZ (u t0) q) i +
              (1 - (p.Q i i : ℝ) / 2) * differenceD (u t0) q i - ∑ j, differenceD (u t0) q j) +
            u' (yIndex q i) * (sourceGradient p (averageZ (u t0) q) i -
              (1 - (p.Q i i : ℝ) / 2) * differenceD (u t0) q i + ∑ j, differenceD (u t0) q j))) +
          tau m h / 4 * ((u' (sIndex q) + u' (tIndex q)) / 2 * ∑ j, differenceD (u t0) q j +
            controlAverage (u t0) q * ∑ j, (u' (xIndex q j) - u' (yIndex q j))) -
          (1 / 8 : ℝ) * (u' (sIndex q) * controlT (u t0) q + controlS (u t0) q * u' (tIndex q)))) t0 := by
  unfold potential
  have hsB : ∀ q, HasDerivAt (fun t => shiftedB h (u t) q)
      ((u' (sIndex q) + u' (tIndex q)) / 2 - tau m h * ∑ j, (u' (xIndex q j) - u' (yIndex q j))) t0 := by
    intro q
    unfold shiftedB controlAverage controlS controlT differenceD copyX copyY
    exact (((hu _).add (hu _)).div_const 2).sub
      ((HasDerivAt.fun_sum (fun j _ => (hu (xIndex q j)).sub (hu (yIndex q j)))).const_mul _)
  have H1 := bv_hasDeriv h (fun t => shiftedB h (u t)) _ t0 hsB
  have H2 : ∀ q, HasDerivAt (fun t => (tau m h)^2 / 4 * correctedCopy p (copyX (u t) q) (copyY (u t) q) +
       tau m h / 4 * controlAverage (u t) q * (∑ j, differenceD (u t) q j) -
       (1 / 8 : ℝ) * controlS (u t) q * controlT (u t) q)
      ((tau m h)^2 / 4 *
          (∑ i, (u' (xIndex q i) * (sourceGradient p (averageZ (u t0) q) i +
              (1 - (p.Q i i : ℝ) / 2) * differenceD (u t0) q i - ∑ j, differenceD (u t0) q j) +
            u' (yIndex q i) * (sourceGradient p (averageZ (u t0) q) i -
              (1 - (p.Q i i : ℝ) / 2) * differenceD (u t0) q i + ∑ j, differenceD (u t0) q j))) +
          tau m h / 4 * ((u' (sIndex q) + u' (tIndex q)) / 2 * ∑ j, differenceD (u t0) q j +
            controlAverage (u t0) q * ∑ j, (u' (xIndex q j) - u' (yIndex q j))) -
          (1 / 8 : ℝ) * (u' (sIndex q) * controlT (u t0) q + controlS (u t0) q * u' (tIndex q))) t0 := by
    intro q
    have hc := cc_hasDeriv p (fun t => copyX (u t) q) (fun t => copyY (u t) q)
      (fun i => u' (xIndex q i)) (fun i => u' (yIndex q i)) t0
      (fun i => hu (xIndex q i)) (fun i => hu (yIndex q i))
    have hA : HasDerivAt (fun t => controlAverage (u t) q) ((u' (sIndex q) + u' (tIndex q)) / 2) t0 :=
      ((hu _).add (hu _)).div_const 2
    have hD : HasDerivAt (fun t => ∑ j, differenceD (u t) q j)
        (∑ j, (u' (xIndex q j) - u' (yIndex q j))) t0 :=
      HasDerivAt.fun_sum (fun j _ => (hu (xIndex q j)).sub (hu (yIndex q j)))
    refine (((hc.const_mul ((tau m h)^2 / 4)).add ((hA.const_mul (tau m h / 4)).mul hD)).sub
      (((hu (sIndex q)).const_mul (1 / 8 : ℝ)).mul (hu (tIndex q)))).congr_deriv ?_
    have hz : averageZ (u t0) q = fun j => (copyX (u t0) q j + copyY (u t0) q j) / 2 := rfl
    rw [hz]
    simp only [differenceD, copyX, copyY, controlS, controlT]
    ring
  exact (H1.add (HasDerivAt.fun_sum (fun q _ => H2 q)))


theorem upd_hasDeriv {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (c a : ι) :
    HasDerivAt (fun t => Function.update v c t a) (if a = c then 1 else 0) (v c) := by
  by_cases hac : a = c
  · subst hac; simp only [Function.update_self, if_true]; exact hasDerivAt_id' _
  · simp only [Function.update_of_ne hac, hac, if_false]; exact hasDerivAt_const _ _

theorem partial_eq {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n)
    (v : Coordinate m n → ℝ) (c : Coordinate m n) :
    coordinatePartial (potential p h) v c =
      (∑ q, (((if sIndex q = c then 1 else 0) + (if tIndex q = c then (1:ℝ) else 0)) / 2 -
          tau m h * ∑ j, ((if xIndex q j = c then 1 else 0) - (if yIndex q j = c then (1:ℝ) else 0))) *
          booleanGradient h (shiftedB h v) q +
        ∑ q, ((tau m h)^2 / 4 *
          (∑ i, ((if xIndex q i = c then (1:ℝ) else 0) * (sourceGradient p (averageZ v q) i +
              (1 - (p.Q i i : ℝ) / 2) * differenceD v q i - ∑ j, differenceD v q j) +
            (if yIndex q i = c then (1:ℝ) else 0) * (sourceGradient p (averageZ v q) i -
              (1 - (p.Q i i : ℝ) / 2) * differenceD v q i + ∑ j, differenceD v q j))) +
          tau m h / 4 * (((if sIndex q = c then 1 else 0) + (if tIndex q = c then (1:ℝ) else 0)) / 2 *
              ∑ j, differenceD v q j +
            controlAverage v q * ∑ j, ((if xIndex q j = c then 1 else 0) -
              (if yIndex q j = c then (1:ℝ) else 0))) -
          (1 / 8 : ℝ) * ((if sIndex q = c then (1:ℝ) else 0) * controlT v q +
            controlS v q * (if tIndex q = c then (1:ℝ) else 0)))) := by
  have H := pot_hasDeriv p h (fun t => Function.update v c t) (fun a => if a = c then 1 else 0) (v c)
    (fun a => upd_hasDeriv v c a)
  simp only [Function.update_eq_self] at H
  exact H.deriv

end PDAux

open PDAux NetworkEquilibriumCLS.LinearNash

theorem solution :
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ),
      IsNormalized p → InCube v → ∀ (q : Fin n) (i : Fin m),
      coordinatePartial (potential p h) v (xIndex q i) =
        (tau m h)^2 / 4 * (sourceGradient p (averageZ v q) i +
          (1 - (p.Q i i : ℝ)/2) * differenceD v q i) - tau m h * residual h v q ∧
      coordinatePartial (potential p h) v (yIndex q i) =
        (tau m h)^2 / 4 * (sourceGradient p (averageZ v q) i -
          (1 - (p.Q i i : ℝ)/2) * differenceD v q i) + tau m h * residual h v q ∧
      coordinatePartial (potential p h) v (sIndex q) =
        residual h v q / 2 + (controlS v q - controlT v q)/16 ∧
      coordinatePartial (potential p h) v (tIndex q) =
        residual h v q / 2 - (controlS v q - controlT v q)/16 := by
  intro m n _ _ p h v _ _ q i
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [partial_eq] <;>
    simp [xIndex, yIndex, sIndex, tIndex, ite_and, Finset.sum_ite_eq', ite_div, mul_ite, ite_mul,
      neg_ite, Finset.sum_add_distrib] <;>
    simp only [NetworkEquilibriumCLS.LinearNash.residual, shiftedB, controlAverage] <;> ring
