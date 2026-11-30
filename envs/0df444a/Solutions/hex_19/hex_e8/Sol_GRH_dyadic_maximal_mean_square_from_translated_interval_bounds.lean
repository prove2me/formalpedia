-- Prove2me | solution 1 for GRH.dyadic_maximal_mean_square_from_translated_interval_bounds
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T15:00:53.356631+00:00
-- url     : https://prove2.me/submissions/802b7921-7202-4d79-ad97-6cbc6df28336

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

private theorem weightedTriangle {ι : Type*} (S : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : ∑ i ∈ S, w i*(x i)^2 ≤ A^2) (hy : ∑ i ∈ S, w i*(y i)^2 ≤ B^2) :
    ∑ i ∈ S, w i*(x i+y i)^2 ≤ (A+B)^2 := by
  let f := fun i => Real.sqrt (w i)*x i
  let g := fun i => Real.sqrt (w i)*y i
  have hs (z : ι → ℝ) : (∑ i ∈ S, (Real.sqrt (w i)*z i)^2)=∑ i ∈ S, w i*(z i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  have hxy : (∑ i ∈ S, w i*x i*y i) ≤ A*B := by
    have hcross := Real.sum_mul_le_sqrt_mul_sqrt S f g
    have he : (∑ i ∈ S, f i*g i)=∑ i ∈ S, w i*x i*y i := by
      apply sum_congr rfl
      intro i hi
      calc
        _ = (Real.sqrt (w i))^2*x i*y i := by dsimp [f,g];ring
        _ = _ := by rw [Real.sq_sqrt (hw i hi)]
    change (∑ i ∈ S, f i*g i) ≤ Real.sqrt (∑ i ∈ S, (Real.sqrt (w i)*x i)^2)*
      Real.sqrt (∑ i ∈ S, (Real.sqrt (w i)*y i)^2) at hcross
    rw [he,hs,hs] at hcross
    exact hcross.trans (mul_le_mul ((Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq hA))
      ((Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq hB)) (Real.sqrt_nonneg _) hA)
  have hsum : (∑ i ∈ S, w i*(x i+y i)^2) =
      (∑ i ∈ S, w i*(x i)^2)+2*(∑ i ∈ S, w i*x i*y i)+(∑ i ∈ S, w i*(y i)^2) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  nlinarith only [hx,hy,hxy]

theorem solution {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (F : ι → ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (blocks : ∀ h j : ℕ,
      (∑ i ∈ S, w i*(F i (h+2^j)-F i h)^2) ≤ (D^2+13*(2:ℝ)^j)*(2:ℝ)^j) :
    ∀ J h : ℕ, ∀ n : ι → ℕ, (∀ i ∈ S, n i ≤ 2^J) →
      (∑ i ∈ S, w i*(F i (h+n i)-F i h)^2) ≤
        (((J:ℝ)+1)*D*Real.sqrt ((2:ℝ)^J)+8*(2:ℝ)^J)^2 := by
  classical
  intro J
  induction J with
  | zero =>
    intro h n hn
    have hbound := blocks h 0
    simp only [pow_zero,mul_one] at hbound
    have cmp : (∑ i ∈ S, w i*(F i (h+n i)-F i h)^2) ≤ ∑ i ∈ S, w i*(F i (h+1)-F i h)^2 := by
      apply sum_le_sum
      intro i hi
      have nh := hn i hi
      by_cases z : n i=0
      · simp only [z,add_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
        exact mul_nonneg (hw i hi) (sq_nonneg _)
      · have hone : n i=1 := by
          simp only [pow_zero] at nh
          omega
        rw [hone]
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,Real.sqrt_one,mul_one]
    exact cmp.trans (by nlinarith only [hbound,hD])
  | succ j ih =>
    intro h n hn
    let H : ℕ := 2^j
    let L : ℝ := (2:ℝ)^j
    let K := ((j:ℝ)+1)*D*Real.sqrt L+8*L
    have hL : 0 < L := by dsimp [L];positivity
    have hK : 0 ≤ K := by dsimp [K];positivity
    let n₁ := fun i => if n i ≤ H then n i else 0
    let n₂ := fun i => n i-H
    let f := fun i => F i (h+n₁ i)-F i h
    let g := fun i => F i (h+H+n₂ i)-F i (h+H)
    let y := fun i => if n i ≤ H then 0 else F i (h+H)-F i h
    have h1 : ∑ i ∈ S, w i*(f i)^2 ≤ K^2 := by
      apply ih
      intro i _
      dsimp only [n₁]
      split_ifs with hh
      · exact hh
      · exact Nat.zero_le _
    have h2 : ∑ i ∈ S, w i*(g i)^2 ≤ K^2 := by
      apply ih
      intro i hi
      have h' := hn i hi
      rw [pow_succ] at h'
      change n i-H ≤ H
      change n i ≤ H*2 at h'
      omega
    have hfg : (∑ i ∈ S, w i*(f i+g i)^2) ≤ 2*K^2 := by
      have eq : (∑ i ∈ S, w i*(f i+g i)^2) =
          (∑ i ∈ S, w i*(f i)^2)+(∑ i ∈ S, w i*(g i)^2) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hh : n i ≤ H
        · simp [g,n₂,Nat.sub_eq_zero_of_le hh]
        · simp [f,n₁,hh]
      rw [eq]
      linarith only [h1,h2]
    have hy : ∑ i ∈ S, w i*(y i)^2 ≤ (D^2+13*L)*L := by
      refine (sum_le_sum (g:=fun i => w i*(F i (h+H)-F i h)^2) ?_).trans (blocks h j)
      intro i hi
      by_cases hh : n i ≤ H
      · simp only [y,hh,if_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
        exact mul_nonneg (hw i hi) (sq_nonneg _)
      · simp only [y,hh,if_false,le_refl]
    let r := Real.sqrt 2
    have hr : r^2=2 := Real.sq_sqrt (by norm_num)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
    have hr2 : r ≤ 3/2 := (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ (3/2:ℝ)^2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hLroot : (Real.sqrt L)^2=L := Real.sq_sqrt hL.le
    have hfg' : (∑ i ∈ S, w i*(f i+g i)^2) ≤ (r*K)^2 := by rw [mul_pow,hr];exact hfg
    have hy' : (∑ i ∈ S, w i*(y i)^2) ≤ (D*Real.sqrt L+4*L)^2 := by
      apply hy.trans
      nlinarith only [mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg L)) hL.le,
        sq_nonneg L,show D^2*(Real.sqrt L)^2=D^2*L by rw [hLroot]]
    have ht := weightedTriangle S w (fun i => f i+g i) y hw (mul_nonneg hr0 hK)
      (by positivity : 0 ≤ D*Real.sqrt L+4*L) hfg' hy'
    have he (i : ι) : f i+g i+y i=F i (h+n i)-F i h := by
      by_cases hh : n i ≤ H
      · simp [f,g,n₁,n₂,y,hh,Nat.sub_eq_zero_of_le hh]
      · have eq : h+H+(n i-H)=h+n i := by omega
        simp only [f,g,n₁,n₂,y,hh,if_false,add_zero,sub_self,zero_add,eq]
        ring
    simp_rw [he] at ht
    apply ht.trans
    apply pow_le_pow_left₀ (by positivity) _ 2
    have he2 : Real.sqrt ((2:ℝ)^(j+1))=r*Real.sqrt L := by
      rw [pow_succ,mul_comm,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [he2,pow_succ,Nat.cast_succ]
    change r*(((j:ℝ)+1)*D*Real.sqrt L+8*L)+(D*Real.sqrt L+4*L) ≤
      ((j:ℝ)+1+1)*D*(r*Real.sqrt L)+8*(L*2)
    nlinarith only [mul_le_mul_of_nonneg_right hr2 hL.le,
      mul_le_mul_of_nonneg_right hr1 (mul_nonneg hD (Real.sqrt_nonneg L))]
