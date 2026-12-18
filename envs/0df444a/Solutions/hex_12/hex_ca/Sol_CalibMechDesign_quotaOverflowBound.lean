-- Prove2me | solution 1 for CalibMechDesign.quotaOverflowBound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:14:37.009711+00:00
-- url     : https://prove2.me/submissions/d483a364-7d2a-4459-b412-9a1540ceb8ec

import Mathlib
open Finset

private theorem variance {X : Type*} [Fintype X] (f : X → ℝ) (hf : f ∈ stdSimplex ℝ X)
    (g : X → ℝ) (hg : ∑ x, f x * g x = 0) (n : ℕ) :
    (∑ h : Fin n → X, (∏ i, f (h i)) * (∑ i, g (h i))^2) = n * ∑ x, f x * (g x)^2 := by
  classical
  let P (n : ℕ) (h : Fin n → X) := ∏ i, f (h i)
  let S (n : ℕ) (h : Fin n → X) := ∑ i, g (h i)
  have hp (n) : ∑ h, P n h = 1 := by simpa [P,hf.2] using (prod_univ_sum (fun _ : Fin n => (univ : Finset X)) (fun _ => f)).symm
  have split (n : ℕ) (F : (Fin (n+1) → X) → ℝ) :
      ∑ h, F h = ∑ x, ∑ h : Fin n → X, F (Fin.cons x h) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp,Fintype.sum_prod_type]; rfl
  have pcons (n : ℕ) (x : X) (h : Fin n → X) : P (n+1) (Fin.cons x h) = f x * P n h := by simp [P,Fin.prod_univ_succ]
  have scons (n : ℕ) (x : X) (h : Fin n → X) : S (n+1) (Fin.cons x h) = g x + S n h := by simp [S,Fin.sum_univ_succ]
  have mean (n) : ∑ h, P n h * S n h = 0 := by
    induction n with
    | zero => simp [P,S]
    | succ n ih =>
      rw [split]; simp only [pcons,scons]
      have he (x : X) (h : Fin n → X) : f x * P n h * (g x + S n h) = (f x * g x) * P n h + f x * (P n h * S n h) := by ring
      simp only [he,sum_add_distrib,← mul_sum,hp,ih,mul_one,mul_zero,add_zero,hg]
  change ∑ h, P n h * (S n h)^2 = _
  induction n with
  | zero => simp [P,S]
  | succ n ih =>
    rw [split]; simp only [pcons,scons]
    have he (x : X) (h : Fin n → X) : f x * P n h * (g x + S n h)^2 =
        (f x * (g x)^2) * P n h + (2 * f x * g x) * (P n h * S n h) + f x * (P n h * (S n h)^2) := by ring
    simp only [he,sum_add_distrib,← mul_sum,hp,mean,ih,mul_one,mul_zero,add_zero,← sum_mul,hf.2,one_mul,Nat.cast_succ]
    ring

theorem solution {X : Type*} [Fintype X] [DecidableEq X] (f : X → ℝ) (hf : f ∈ stdSimplex ℝ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ), m < n →
      (∑ h : Fin m → X, (∏ i, f (h i)) *
        (if ∃ j, (n:ℝ)*f j < ∑ i, (if h i = j then (1:ℝ) else 0) then 1 else 0)) ≤
        (m:ℝ)*C/((n:ℝ)-m)^2 := by
  classical
  let g (j x : X) := (if x = j then (1:ℝ) else 0) - f j
  let V (j : X) := ∑ x, f x * (g j x)^2
  let K (j : X) := V j / (f j)^2
  have hV j : 0 ≤ V j := sum_nonneg fun x _ => mul_nonneg (hf.1 x) (sq_nonneg _)
  refine ⟨∑ j, K j, sum_nonneg (fun j _ => div_nonneg (hV j) (sq_nonneg _)),?_⟩
  intro m n hmn
  let P (h : Fin m → X) := ∏ i, f (h i)
  let N (h : Fin m → X) (j : X) := ∑ i, if h i = j then (1:ℝ) else 0
  let D := (n:ℝ) - m
  have hD : 0 < D := sub_pos.mpr (by exact_mod_cast hmn)
  have hP h : 0 ≤ P h := prod_nonneg fun i _ => hf.1 _
  have hvar j : (∑ h, P h * (N h j - (m:ℝ)*f j)^2) = m*V j := by
    have hg : ∑ x, f x * g j x = 0 := by simp [g,mul_sub,mul_ite,← sum_mul,hf.2,sum_sub_distrib]
    simpa [P,N,V,g,sum_sub_distrib] using variance f hf (g j) hg m
  have hbad (j) :
      (∑ h, P h * (if (n:ℝ)*f j < N h j then 1 else 0)) ≤ m*K j / D^2 := by
    by_cases hz : f j = 0
    · have hzero h : P h * (if (n:ℝ)*f j < N h j then 1 else 0) = 0 := by
        split_ifs with hh
        · obtain ⟨i,hi⟩ : ∃ i, h i = j := by
            by_contra! he
            simp [N,he,hz] at hh
          simp [P,prod_eq_zero (f := fun k => f (h k)) (mem_univ i) ((congrArg f hi).trans hz)]
        · simp
      simp only [hzero,sum_const_zero]; simp [K,hz]
    have hpos := (hf.1 j).lt_of_ne' hz
    have key h : P h * (if (n:ℝ)*f j < N h j then 1 else 0) ≤
        P h * (N h j - (m:ℝ)*f j)^2 / (D * f j)^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (mul_pos hD hpos))]
      split_ifs with hh
      · rw [mul_one]
        apply mul_le_mul_of_nonneg_left _ (hP h)
        apply pow_le_pow_left₀ (mul_nonneg hD.le hpos.le) _ 2
        dsimp [D]; linarith [show ((n:ℝ)-m)*f j = n*f j - m*f j by ring]
      · simp [mul_nonneg (hP _) (sq_nonneg _)]
    refine (sum_le_sum (fun h _ => key h)).trans_eq ?_
    rw [← sum_div,hvar]; dsimp [K]; field_simp <;> ring
  change (∑ h, P h * (if ∃ j, (n:ℝ)*f j < N h j then 1 else 0)) ≤ _
  calc
    _ ≤ ∑ h, ∑ j, P h * (if (n:ℝ)*f j < N h j then 1 else 0) := by
      apply sum_le_sum; intro h _
      have hn j : 0 ≤ P h * (if (n:ℝ)*f j < N h j then 1 else 0) := by split_ifs <;> simp [hP]
      split_ifs with hh
      · obtain ⟨j,hj⟩ := hh
        simpa only [if_pos hj] using (single_le_sum (s := univ) (fun j _ => hn j) (mem_univ j))
      · simp only [mul_zero]; exact sum_nonneg fun j _ => hn j
    _ ≤ _ := by rw [sum_comm]; simpa only [← sum_div,← mul_sum,D] using sum_le_sum (s := univ) (fun j _ => hbad j)
