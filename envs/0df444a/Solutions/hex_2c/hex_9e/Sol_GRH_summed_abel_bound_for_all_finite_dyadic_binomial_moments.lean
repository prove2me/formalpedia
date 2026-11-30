-- Prove2me | solution 1 for GRH.summed_abel_bound_for_all_finite_dyadic_binomial_moments
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:19:44.719834+00:00
-- url     : https://prove2.me/submissions/d67aa1bb-0c6b-4b53-b86f-9698e1dac87f

import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BinomialMoebius

private theorem next (x r : ℝ) (n k : ℕ) :
    weight x r (n+1) k = x*weight x r n k + r*(if k=0 then 0 else weight x r n (k-1)) := by
  cases k with
  | zero => simp [weight,pow_succ,mul_comm]
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    rcases lt_trichotomy k n with h|e|h
    · have h1 : n+1-(k+1)=n-k := by omega
      have h2 : x^(n-k)=x^(n-(k+1))*x := by rw [show n-k=n-(k+1)+1 by omega,pow_succ]
      simp only [weight,Nat.choose_succ_succ',Nat.cast_add,h1,h2,pow_succ r]
      ring
    · subst k
      simp [weight,pow_succ,mul_comm]
    · have e1 : n+1<k+1 := by omega
      have e2 : n<k+1 := by omega
      simp [weight,Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt e1,Nat.choose_eq_zero_of_lt e2]

private theorem geometricMoments (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    let G := 1/(1-z)
    (∑ n ∈ range N, z^n) ≤ G ∧ (N:ℝ)*z^N ≤ G ∧
      (∑ n ∈ range N, ((n:ℝ)+1)*z^n) ≤ G^2 := by
  let G := 1/(1-z)
  have hp : 0 < 1-z := by linarith
  have hG : G*(1-z)=1 := by dsimp only [G];field_simp
  have h0 : (∑ n ∈ range N, z^n) ≤ G := by
    apply (le_div_iff₀ hp).mpr
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg hz N]
  have h1 : (N:ℝ)*z^N ≤ G := by
    refine le_trans ?_ h0
    calc
      _ = ∑ _n ∈ range N, z^N := by simp
      _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_of_le_one hz hz1.le (mem_range.mp hn).le)
  have ident (m : ℕ) : (∑ n ∈ range m, ((n:ℝ)+1)*z^n)*(1-z) =
      (∑ n ∈ range m, z^n)-(m:ℝ)*z^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ,Nat.cast_succ,pow_succ]
      rw [add_mul,ih]
      ring
  refine ⟨h0,h1,?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [ident,show G^2*(1-z)=G by rw [pow_two,mul_assoc,hG,mul_one]]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hz _))).trans h0

private theorem rowMass (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (n K : ℕ) :
    (∑ k ∈ range K, weight x r n k) ≤ (x+r)^n := by
  have p (k : ℕ) : 0 ≤ weight x r n k := by unfold weight;positivity
  have bound : (∑ k ∈ range K, weight x r n k) ≤ ∑ k ∈ range (n+1), weight x r n k := by
    by_cases h : K≤n+1
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => p k)
    · apply le_of_eq
      symm
      exact sum_subset (range_mono (by omega)) (fun k _ hn => by
        have lt : n<k := by simpa using hn
        simp [weight,Nat.choose_eq_zero_of_lt lt])
  rw [add_comm x r,add_pow]
  exact bound

private theorem variation (x r : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r) (n K : ℕ) :
    (∑ k ∈ range K, |weight x r n k-weight x r (n+1) k|) ≤ (1-x+r)*(x+r)^n := by
  let w := weight x r n
  let v := fun k : ℕ => if k=0 then 0 else w (k-1)
  have hw (k : ℕ) : 0 ≤ w k := by unfold w weight;positivity
  have hv (k : ℕ) : 0 ≤ v k := by dsimp only [v];split <;> first | exact le_rfl | exact hw _
  have h := rowMass x r hx hr n K
  change (∑ k ∈ range K, w k) ≤ (x+r)^n at h
  have shifted : (∑ k ∈ range K, v k) ≤ (x+r)^n := by
    cases K with
    | zero => simpa using pow_nonneg (add_nonneg hx hr) n
    | succ L =>
      rw [sum_range_succ']
      simpa [v,w] using rowMass x r hx hr n L
  calc
    _ ≤ ∑ k ∈ range K, ((1-x)*w k+r*v k) := by
      apply sum_le_sum
      intro k _
      rw [next]
      change |w k-(x*w k+r*v k)| ≤ _
      rw [show w k-(x*w k+r*v k)=(1-x)*w k-r*v k by ring]
      simpa only [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (hw k)),
        abs_of_nonneg (mul_nonneg hr (hv k))] using abs_sub ((1-x)*w k) (r*v k)
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx1))
        (mul_le_mul_of_nonneg_left shifted hr)).trans_eq (by ring)

theorem solution (a : ℕ → ℂ) (j N K : ℕ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (partialBound : ∀ m ≤ N, ‖∑ n ∈ range m, a n‖ ≤ A+B*m) :
    (∑ k ∈ range K, ‖momentAt a N (center j) (radius j) k‖) ≤
      8*A+32*(scale j:ℝ)*B := by
  let D : ℝ := scale j
  let x := center j
  let r := radius j
  let z := x+r
  let S := fun m : ℕ => ∑ n ∈ range m, a n
  have hD1 : 1 ≤ D := by change (1:ℝ) ≤ ((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hD : 0<D := by linarith
  have hx : 0≤x := by change 0 ≤ 1-1/D;linarith only [(div_le_one hD).mpr hD1]
  have hx1 : x ≤ 1 := by change 1-1/D ≤ 1;linarith only [show 0≤1/D by positivity]
  have hr : 0≤r := by change 0≤3/(4*D);positivity
  have z0 : 0 ≤ z := add_nonneg hx hr
  have hz : 1-z=1/(4*D) := by dsimp only [z,x,r,center,radius,D];ring
  have z1 : z<1 := by linarith only [hz,show 0<1/(4*D) by positivity]
  have hvar : 1-x+r=7/(4*D) := by dsimp only [x,r,center,radius,D];ring
  have geo := geometricMoments z z0 z1 N
  dsimp only at geo
  rw [hz,one_div_one_div] at geo
  let w := weight x r
  have pos (n k : ℕ) : 0≤w n k := by unfold w weight;positivity
  have identity (m k : ℕ) : (∑ n ∈ range m, a n*(w n k:ℂ)) =
      S m*(w m k:ℂ)+∑ n ∈ range m, S (n+1)*((w n k-w (n+1) k:ℝ):ℂ) := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [sum_range_succ,ih,sum_range_succ,show S (m+1)=S m+a m from sum_range_succ ..,Complex.ofReal_sub]
      ring
  have one (k : ℕ) : ‖momentAt a N x r k‖ ≤ ‖S N‖*w N k+
      ∑ n ∈ range N, ‖S (n+1)‖*|w n k-w (n+1) k| := by
    change ‖∑ n ∈ range N, a n*(w n k:ℂ)‖ ≤ _
    rw [identity]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos N k)]
    · exact (norm_sum_le ..).trans_eq (sum_congr rfl (fun n _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]))
  have edge : (∑ k ∈ range K, ‖S N‖*w N k) ≤ A+4*D*B := by
    rw [←mul_sum]
    have p := mul_le_mul (partialBound N le_rfl) (rowMass x r hx hr N K)
      (sum_nonneg (fun k _ => pos N k)) (show 0≤A+B*N by positivity)
    change ‖S N‖*(∑ k ∈ range K, w N k) ≤ (A+B*N)*z^N at p
    nlinarith only [p,mul_le_mul_of_nonneg_left (pow_le_one₀ z0 z1.le (n:=N)) hA,mul_le_mul_of_nonneg_right geo.2.1 hB]
  have differences : (∑ k ∈ range K, ∑ n ∈ range N, ‖S (n+1)‖*|w n k-w (n+1) k|) ≤ 7*A+28*D*B := by
    rw [sum_comm]
    calc
      _ ≤ ∑ n ∈ range N, (7/(4*D))*(A*z^n+B*(((n:ℝ)+1)*z^n)) := by
        apply sum_le_sum
        intro n hn
        rw [←mul_sum]
        have v := variation x r hx hx1 hr n K
        rw [hvar] at v
        have p := mul_le_mul (partialBound (n+1) (mem_range.mp hn)) v (sum_nonneg (fun k _ => abs_nonneg _))
          (show 0≤A+B*((n+1:ℕ):ℝ) by positivity)
        push_cast at p
        exact p.trans_eq (by change (A+B*((n:ℝ)+1))*(7/(4*D)*z^n)=_;ring)
      _ = (7/(4*D))*(A*(∑ n ∈ range N, z^n)+B*(∑ n ∈ range N, ((n:ℝ)+1)*z^n)) := by
        rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum]
      _ ≤ (7/(4*D))*(A*(4*D)+B*(4*D)^2) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left geo.1 hA) (mul_le_mul_of_nonneg_left geo.2.2 hB)) (by positivity)
      _ = _ := by field_simp;ring
  have s := sum_le_sum (s:=range K) (fun k _ => one k)
  rw [sum_add_distrib] at s
  change (∑ k ∈ range K, ‖momentAt a N x r k‖) ≤ 8*A+32*D*B
  linarith only [s,edge,differences]
