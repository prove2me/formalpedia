-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_6_1_y4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:58:43.89227+00:00
-- url     : https://prove2.me/submissions/dfbf4fee-851a-4820-84bd-30637e904c7c

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y4`

Title: Explicit recursive coefficient y4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

noncomputable section

private lemma y4_falling_bound (n : ℤ) (r : ℕ)
    (hr : ‖(n : ℂ)‖ ≤ (r : ℝ)) (k : ℕ) (hk : k ≤ r) :
    ‖ch13Falling n k‖ ≤ (2 * (r : ℝ)) ^ k := by
  induction k with
  | zero => simp [ch13Falling]
  | succ k ih =>
    have he : ch13Falling n (k+1) =
        ch13Falling n k * ((n - (k : ℤ) : ℤ) : ℂ) := by
      simp only [ch13Falling, Finset.prod_range_succ]
    have hk' : (k : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (show k ≤ r by omega)
    have hb : ‖((n - (k : ℤ) : ℤ) : ℂ)‖ ≤ 2 * (r : ℝ) := by
      push_cast
      calc
        _ ≤ ‖(n : ℂ)‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by
          have hkn : ‖(k : ℂ)‖ = (k : ℝ) := by simp
          rw [hkn]
          linarith
    rw [he, norm_mul, pow_succ]
    exact mul_le_mul (ih (by omega)) hb (norm_nonneg _) (by positivity)

-- Both integer tails are eventually dominated by a polynomial times a geometric
-- sequence. No nonvanishing assumption about the theta denominator is needed.
private lemma y4_theta_summable (q : ℂ) (hq : ‖q‖ < 1) (m k e : ℕ) :
    Summable (fun n : ℤ =>
      (-1 : ℂ) ^ n * ch13Falling n k *
        q ^ (n*n+(m : ℤ)*n+(e : ℤ)).toNat) := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq
  have hg : Summable (fun n : ℕ =>
      (2 : ℝ)^k * ((n : ℝ)^k * ‖q‖^n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left ((2 : ℝ)^k)
  have haux (s : ℤ) (hs : s = 1 ∨ s = -1) :
      Summable (fun n : ℕ =>
        (-1 : ℂ) ^ (s*(n : ℤ)) * ch13Falling (s*(n : ℤ)) k *
          q ^ ((s*(n : ℤ))*(s*(n : ℤ))+
            (m : ℤ)*(s*(n : ℤ))+(e : ℤ)).toNat) := by
    apply hg.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (k+m+1)] with n hn
    have hnk : k ≤ n := by omega
    have hnm : (m : ℤ)+1 ≤ (n : ℤ) := by
      exact_mod_cast (show m+1 ≤ n by omega)
    have hnn : (0 : ℤ) ≤ (n : ℤ) := by positivity
    have he : (n : ℤ) ≤ (s*(n : ℤ))*(s*(n : ℤ))+
        (m : ℤ)*(s*(n : ℤ))+(e : ℤ) := by
      have hprod := mul_nonneg hnn (sub_nonneg.mpr hnm)
      have hprod' := mul_nonneg hnn (show (0 : ℤ) ≤ (m : ℤ) by positivity)
      have he0 : (0 : ℤ) ≤ (e : ℤ) := by positivity
      rcases hs with rfl | rfl
      · simp only [one_mul]
        nlinarith
      · simp only [neg_one_mul]
        nlinarith
    have he' : n ≤ ((s*(n : ℤ))*(s*(n : ℤ))+
        (m : ℤ)*(s*(n : ℤ))+(e : ℤ)).toNat := by omega
    have hnrm : ‖((s*(n : ℤ) : ℤ) : ℂ)‖ ≤ (n : ℝ) := by
      rcases hs with rfl | rfl <;> simp
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    calc
      _ ≤ (2*(n : ℝ))^k * ‖q‖^n :=
        mul_le_mul (y4_falling_bound _ n hnrm k hnk)
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le he')
          (pow_nonneg (norm_nonneg q) _) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [one_mul] using haux 1 (Or.inl rfl),
    by simpa only [neg_one_mul] using haux (-1) (Or.inr rfl)⟩

private def y4Reflection (m : ℕ) : ℤ ≃ ℤ where
  toFun n := -(m : ℤ)-n
  invFun n := -(m : ℤ)-n
  left_inv n := by
    change -(m : ℤ) - (-(m : ℤ) - n) = n
    ring
  right_inv n := by
    change -(m : ℤ) - (-(m : ℤ) - n) = n
    ring

private lemma y4_reflected_sign (m : ℕ) (n : ℤ) :
    (-1 : ℂ) ^ (-(m : ℤ)-n) = (-1 : ℂ)^m * (-1 : ℂ)^n := by
  have hneg (a : ℤ) : (-1 : ℂ)^(-a) = (-1 : ℂ)^a := by
    simpa only [inv_neg, inv_one] using (inv_zpow' (-1 : ℂ) a).symm
  rw [show -(m : ℤ)-n = -(m : ℤ)+(-n) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    hneg (m : ℤ), hneg n, zpow_natCast]

-- Reflection n ↦ -m-n preserves the exponent. The sign changes exactly
-- when m is odd. This transfers a pointwise falling-factorial identity to
-- an identity of the actual bilateral sums.
set_option maxHeartbeats 4000000 in
private lemma y4_reflect (q : ℂ) (hq : ‖q‖ < 1) (m k e : ℕ)
    (a b c d : ℂ)
    (h : ∀ n : ℤ, ch13Falling n k +
        (-1 : ℂ)^m * ch13Falling (-(m : ℤ)-n) k =
      a*ch13Falling n 0+b*ch13Falling n 1+
        c*ch13Falling n 2+d*ch13Falling n 3) :
    2*ch13ThetaScaled (m : ℤ) k e q =
      a*ch13ThetaScaled (m : ℤ) 0 e q+
      b*ch13ThetaScaled (m : ℤ) 1 e q+
      c*ch13ThetaScaled (m : ℤ) 2 e q+
      d*ch13ThetaScaled (m : ℤ) 3 e q := by
  let f (i : ℕ) (n : ℤ) : ℂ :=
    (-1 : ℂ)^n * ch13Falling n i *
      q^(n*n+(m : ℤ)*n+(e : ℤ)).toNat
  have hs (i : ℕ) : HasSum (f i) (ch13ThetaScaled (m : ℤ) i e q) := by
    unfold ch13ThetaScaled
    exact (y4_theta_summable q hq m i e).hasSum
  have hr : HasSum (fun n : ℤ => f k (y4Reflection m n))
      (ch13ThetaScaled (m : ℤ) k e q) := by
    change HasSum (f k ∘ y4Reflection m) (ch13ThetaScaled (m : ℤ) k e q)
    exact (y4Reflection m).hasSum_iff.mpr (hs k)
  have hl := (hs k).add hr
  have hh : HasSum (fun n : ℤ => a*f 0 n+b*f 1 n+c*f 2 n+d*f 3 n)
      (a*ch13ThetaScaled (m : ℤ) 0 e q+
       b*ch13ThetaScaled (m : ℤ) 1 e q+
       c*ch13ThetaScaled (m : ℤ) 2 e q+
       d*ch13ThetaScaled (m : ℤ) 3 e q) :=
    ((((hs 0).mul_left a).add ((hs 1).mul_left b)).add
      ((hs 2).mul_left c)).add ((hs 3).mul_left d)
  have hfun :
      (fun n : ℤ => a*f 0 n+b*f 1 n+c*f 2 n+d*f 3 n) =
        (fun n : ℤ => f k n+f k (y4Reflection m n)) := by
    funext n
    change a*f 0 n+b*f 1 n+c*f 2 n+d*f 3 n =
      f k n+f k (-(m : ℤ)-n)
    dsimp only [f]
    have he : (-(m : ℤ)-n)*(-(m : ℤ)-n)+
        (m : ℤ)*(-(m : ℤ)-n)+(e : ℤ) =
          n*n+(m : ℤ)*n+(e : ℤ) := by ring
    rw [he, y4_reflected_sign m n]
    calc
      _ = ((-1 : ℂ)^n*q^(n*n+(m : ℤ)*n+(e : ℤ)).toNat) *
          (a*ch13Falling n 0+b*ch13Falling n 1+
            c*ch13Falling n 2+d*ch13Falling n 3) := by ring
      _ = _ := by rw [← h n]; ring
  rw [hfun] at hh
  simpa only [two_mul] using hl.unique hh

-- The finite encodings below exhaust the multiplicity partitions for j ≤ 4.
-- These are finite decidable equalities, independent of q and of any analysis.
set_option maxHeartbeats 8000000 in
private lemma y4_part0 : ch13Partitions 0 = {(![] : Fin 0 → Fin 1)} := by decide

set_option maxHeartbeats 8000000 in
private lemma y4_part1 : ch13Partitions 1 = {(![1] : Fin 1 → Fin 2)} := by decide

set_option maxHeartbeats 8000000 in
private lemma y4_part2 : ch13Partitions 2 =
    {(![2,0] : Fin 2 → Fin 3), ![0,1]} := by decide

set_option maxHeartbeats 8000000 in
private lemma y4_part3 : ch13Partitions 3 =
    {(![3,0,0] : Fin 3 → Fin 4), ![1,1,0], ![0,0,1]} := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma y4_part4 : ch13Partitions 4 =
    {(![4,0,0,0] : Fin 4 → Fin 5), ![2,1,0,0], ![0,2,0,0],
      ![1,0,1,0], ![0,0,0,1]} := by decide

private lemma y4_poch0 (q : ℂ) : qPoch q q 0 = 1 := by simp [qPoch]

set_option maxHeartbeats 8000000 in
private lemma y4_rec1 (q : ℂ) (y : ℕ → ℂ) (hy1 : y 1 = 0) :
    ch13Rec q y 1 = -(ch13ThetaScaled 2 0 1 q / qPoch q q 1) := by
  simp (disch := decide) [ch13Rec, Finset.sum_range_succ, Finset.sum_insert,
    y4_part0, y4_part1, Fin.sum_univ_succ, Fin.prod_univ_succ, y4_poch0, hy1] <;>
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, div_eq_mul_inv, mul_inv] <;> ring

set_option maxHeartbeats 8000000 in
private lemma y4_rec2 (q : ℂ) (y : ℕ → ℂ) (hy2 : y 2 = 0) :
    ch13Rec q y 2 =
      ch13ThetaScaled 3 0 3 q/qPoch q q 2+
      y 1*(ch13ThetaScaled 2 1 1 q/qPoch q q 1)+
      (y 1)^2*ch13ThetaScaled 1 2 0 q/2 := by
  simp (disch := decide) [ch13Rec, Finset.sum_range_succ, Finset.sum_insert,
    y4_part0, y4_part1, y4_part2, Fin.sum_univ_succ, Fin.prod_univ_succ,
    y4_poch0, hy2] <;>
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, div_eq_mul_inv, mul_inv] <;> ring

set_option maxHeartbeats 8000000 in
private lemma y4_rec3 (q : ℂ) (y : ℕ → ℂ) (hy2 : y 2 = 0) (hy3 : y 3 = 0) :
    ch13Rec q y 3 =
      -(ch13ThetaScaled 4 0 6 q/qPoch q q 3)-
      y 1*(ch13ThetaScaled 3 1 3 q/qPoch q q 2)-
      (y 1)^2*(ch13ThetaScaled 2 2 1 q/qPoch q q 1)/2-
      (y 1)^3*ch13ThetaScaled 1 3 0 q/6 := by
  simp (disch := decide) [ch13Rec, Finset.sum_range_succ, Finset.sum_insert,
    y4_part0, y4_part1, y4_part2, y4_part3, Fin.sum_univ_succ, Fin.prod_univ_succ,
    y4_poch0, hy2, hy3] <;>
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, div_eq_mul_inv, mul_inv] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma y4_rec4 (q : ℂ) (y : ℕ → ℂ) (hy2 : y 2 = 0) (hy4 : y 4 = 0) :
    ch13Rec q y 4 =
      ch13ThetaScaled 5 0 10 q/qPoch q q 4+
      y 1*(ch13ThetaScaled 4 1 6 q/qPoch q q 3)+
      (y 1)^2*(ch13ThetaScaled 3 2 3 q/qPoch q q 2)/2+
      (y 1)^3*(ch13ThetaScaled 2 3 1 q/qPoch q q 1)/6+
      y 3*(ch13ThetaScaled 2 1 1 q/qPoch q q 1)+
      (y 1)^4*ch13ThetaScaled 1 4 0 q/24+
      y 1*y 3*ch13ThetaScaled 1 2 0 q := by
  simp (disch := decide) [ch13Rec, Finset.sum_range_succ, Finset.sum_insert,
    y4_part0, y4_part1, y4_part2, y4_part3, y4_part4,
    Fin.sum_univ_succ, Fin.prod_univ_succ, y4_poch0, hy2, hy4] <;>
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, div_eq_mul_inv, mul_inv] <;> ring

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 8000000 in
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    ch13Y (q : ℂ) 4 = ch13Y (q : ℂ) 1 * ch13Y (q : ℂ) 3 := by
  let z : ℂ := (q : ℂ)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  let D := ch13ThetaScaled 1 1 0 z
  change ch13Y z 4 = ch13Y z 1 * ch13Y z 3
  by_cases hD : D = 0
  · have hd : ch13ThetaScaled 1 1 0 z = 0 := hD
    simp [ch13Y, ch13YVec, hd]
  have h10 := y4_reflect z hz 1 0 0 0 0 0 0 (by
    intro n
    norm_num [ch13Falling])
  have t10 : ch13ThetaScaled 1 0 0 z = 0 := by
    linear_combination (1/2 : ℂ)*h10
  have h30 := y4_reflect z hz 3 0 3 0 0 0 0 (by
    intro n
    norm_num [ch13Falling])
  have t30 : ch13ThetaScaled 3 0 3 z = 0 := by
    linear_combination (1/2 : ℂ)*h30
  have h50 := y4_reflect z hz 5 0 10 0 0 0 0 (by
    intro n
    norm_num [ch13Falling])
  have t50 : ch13ThetaScaled 5 0 10 z = 0 := by
    linear_combination (1/2 : ℂ)*h50
  have h21 := y4_reflect z hz 2 1 1 (-2) 0 0 0 (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t21 : ch13ThetaScaled 2 1 1 z = -ch13ThetaScaled 2 0 1 z := by
    linear_combination (1/2 : ℂ)*h21
  have h41 := y4_reflect z hz 4 1 6 (-4) 0 0 0 (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t41 : ch13ThetaScaled 4 1 6 z = -2*ch13ThetaScaled 4 0 6 z := by
    linear_combination (1/2 : ℂ)*h41
  have h12 := y4_reflect z hz 1 2 0 (-2) (-4) 0 0 (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t12 : ch13ThetaScaled 1 2 0 z = -2*D := by
    dsimp [D]
    linear_combination (1/2 : ℂ)*h12-t10
  have h32 := y4_reflect z hz 3 2 3 (-12) (-8) 0 0 (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t32 : ch13ThetaScaled 3 2 3 z = -4*ch13ThetaScaled 3 1 3 z := by
    linear_combination (1/2 : ℂ)*h32-6*t30
  have h23 := y4_reflect z hz 2 3 1 (-24) (-36) (-12) 0 (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t23 : ch13ThetaScaled 2 3 1 z =
      -6*ch13ThetaScaled 2 2 1 z+6*ch13ThetaScaled 2 0 1 z := by
    linear_combination (1/2 : ℂ)*h23-18*t21
  have h14 := y4_reflect z hz 1 4 0 (-24) (-96) (-72) (-16) (by
    intro n
    norm_num [ch13Falling, Finset.prod_range_succ] <;> push_cast <;> ring)
  have t14 : ch13ThetaScaled 1 4 0 z =
      -8*ch13ThetaScaled 1 3 0 z+24*D := by
    have ht := t12
    dsimp [D] at ht ⊢
    linear_combination (1/2 : ℂ)*h14-12*t10-36*ht
  let a := ch13Y z 1
  let b := ch13Y z 3
  have ha' : a = ch13Rec z (ch13YVec z 0) 1/D := rfl
  have ha : a*D = -(ch13ThetaScaled 2 0 1 z/qPoch z z 1) := by
    rw [ha', y4_rec1 z (ch13YVec z 0) (by rfl)]
    exact div_mul_cancel₀ _ hD
  have hA : ch13ThetaScaled 2 0 1 z/qPoch z z 1 = -(a*D) := by
    linear_combination ha
  have hB : ch13ThetaScaled 2 1 1 z/qPoch z z 1 = a*D := by
    rw [t21, neg_div, hA, neg_neg]
  have v11 : ch13YVec z 1 1 = a := rfl
  have v12 : ch13YVec z 1 2 = 0 := rfl
  have r2 : ch13Rec z (ch13YVec z 1) 2 = 0 := by
    rw [y4_rec2 z (ch13YVec z 1) v12, v11, t30, hB, t12]
    ring
  have v22 : ch13YVec z 2 2 = 0 := by
    change ch13Rec z (ch13YVec z 1) 2/D = 0
    rw [r2, zero_div]
  have v21 : ch13YVec z 2 1 = a := rfl
  have v23 : ch13YVec z 2 3 = 0 := rfl
  have hb' : b = ch13Rec z (ch13YVec z 2) 3/D := rfl
  have hb : b*D =
      -(ch13ThetaScaled 4 0 6 z/qPoch z z 3)-
      a*(ch13ThetaScaled 3 1 3 z/qPoch z z 2)-
      a^2*(ch13ThetaScaled 2 2 1 z/qPoch z z 1)/2-
      a^3*ch13ThetaScaled 1 3 0 z/6 := by
    rw [hb', y4_rec3 z (ch13YVec z 2) v22 v23, v21]
    exact div_mul_cancel₀ _ hD
  have v31 : ch13YVec z 3 1 = a := rfl
  have v32 : ch13YVec z 3 2 = 0 := by
    change ch13YVec z 2 2 = 0
    exact v22
  have v33 : ch13YVec z 3 3 = b := rfl
  have v34 : ch13YVec z 3 4 = 0 := rfl
  have hC4 : ch13ThetaScaled 4 1 6 z/qPoch z z 3 =
      -2*(ch13ThetaScaled 4 0 6 z/qPoch z z 3) := by rw [t41]; ring
  have hC3 : ch13ThetaScaled 3 2 3 z/qPoch z z 2 =
      -4*(ch13ThetaScaled 3 1 3 z/qPoch z z 2) := by rw [t32]; ring
  have hC2 : ch13ThetaScaled 2 3 1 z/qPoch z z 1 =
      -6*(ch13ThetaScaled 2 2 1 z/qPoch z z 1)-6*a*D := by
    calc
      _ = -6*(ch13ThetaScaled 2 2 1 z/qPoch z z 1)+
          6*(ch13ThetaScaled 2 0 1 z/qPoch z z 1) := by rw [t23]; ring
      _ = _ := by rw [hA]; ring
  have r4 : ch13Rec z (ch13YVec z 3) 4 = a*b*D := by
    rw [y4_rec4 z (ch13YVec z 3) v32 v34, v31, v33,
      t50, hC4, hC3, hC2, hB, t14, t12]
    linear_combination (-2*a)*hb
  change ch13Rec z (ch13YVec z 3) 4/D = a*b
  rw [r4]
  field_simp [hD]

