-- Prove2me | solution 1 for CalibMechDesign.prefixContinuationTest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:50.046226+00:00
-- url     : https://prove2.me/submissions/13275c89-f670-45c4-ba0d-f55de3389e8c

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical Filter Topology

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hp : ∀ k n (e : k ≤ n) s (h : Word Θ A k), ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (k) (h : Word Θ A k) (g : A → Θ → Ω → ℝ) :
    let late (i : ℕ) := if k ≤ i then ∑ s, ∑ y : Word Θ A (i+1),
      (if Hit h y then P (i+1) s y * g (y (Fin.last i)).2 (y (Fin.last i)).1 s else 0) else 0
    Tendsto (fun T => test P h T g - (1/(T:ℝ))*∑ i : Fin T, late i.val) atTop (𝓝 0) := by
  classical
  intro late
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z : A × Θ × Ω => |g z.1 z.2.1 z.2.2|)).bddAbove
  let B := max 0 C
  have hb : 0 ≤ B := le_max_left .. 
  have hg a t s : |g a t s| ≤ B := (hC (Set.mem_range_self (a,t,s))).trans (le_max_right ..)
  let V T (i : Fin T) := ∑ s, ∑ x : Word Θ A T, if Hit h x then P T s x * g (x i).2 (x i).1 s else 0
  have htest T : test P h T g = (1/(T:ℝ)) * ∑ i, V T i := by
    unfold test marked
    simp only [sum_mul,ite_mul,zero_mul]
    conv_lhs => enter [2,s,2,t]; rw [sum_comm]
    conv_lhs => enter [2,s]; rw [sum_comm]
    simp only [V,mul_sum]
    conv_rhs => rw [sum_comm]; enter [2,s]; rw [sum_comm]
    apply sum_congr rfl; intro s _; apply sum_congr rfl; intro x _
    by_cases ex : Hit h x
    · simp only [ex,if_true,freq,mul_sum,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero,mul_one]
      conv_lhs => enter [2,t]; rw [sum_comm]
      rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [← Fintype.sum_prod_type (f := fun y : Θ × A => if x i = y then (P T s x * (1 / (T:ℝ))) * g y.2 y.1 s else 0)]
      simp [mul_left_comm,mul_assoc]
    · simp [ex]
  have hlate T (i : Fin T) (hi : k ≤ i.val) : V T i = late i.val := by
    simp only [V,late,if_pos hi]; apply sum_congr rfl; intro s _
    let j := i.val+1
    have e : j ≤ T := i.isLt
    let w (y : Word Θ A j) := if Hit h y then g (y (Fin.last i.val)).2 (y (Fin.last i.val)).1 s else 0
    have hh x : Hit h (take e x) ↔ Hit h x := by
      constructor
      · rintro ⟨h1,eq⟩; exact ⟨h1.trans e,eq⟩
      · rintro ⟨h1,eq⟩; exact ⟨hi.trans (Nat.le_succ _),eq⟩
    have hy (x : Word Θ A T) : P T s x * w (take e x) = (if Hit h x then P T s x * g (x i).2 (x i).1 s else 0) := by
      simp only [w,hh,mul_ite,mul_zero]; rfl
    simp_rw [← hy]
    calc
      _ = ∑ y : Word Θ A j, (∑ x, if take e x = y then P T s x else 0)*w y := by
        simp only [sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
      _ = _ := by simp only [hp,w,mul_ite,mul_zero]; rfl
  have hsmall T (i : Fin T) : |V T i| ≤ B := by
    have z (s) (x : Word Θ A T) : |if Hit h x then P T s x * g (x i).2 (x i).1 s else 0| ≤ P T s x * B := by
      by_cases hh : Hit h x
      · simp only [hh,if_true,abs_mul,abs_of_nonneg ((hP T).1 (s,x))]; exact mul_le_mul_of_nonneg_left (hg ..) ((hP T).1 (s,x))
      · simp only [hh,if_false,abs_zero]; exact mul_nonneg ((hP T).1 (s,x)) hb
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun s _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun x _ => z s x)))).trans_eq ?_)
    simp only [← sum_mul,← Fintype.sum_prod_type (f := fun (z : Ω × Word Θ A T) => P T z.1 z.2),(hP T).2,one_mul]
  have hbound T : |test P h T g - (1/(T:ℝ))*∑ i : Fin T, late i.val| ≤ (k*B)/(T:ℝ) := by
    rw [htest,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(T:ℝ))]
    simp only [div_eq_inv_mul,mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ i : Fin T, |V T i-late i.val| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i : Fin T, (if i.val < k then B else 0) := by
        apply sum_le_sum; intro i _
        by_cases e : k ≤ i.val
        · simp [hlate T i e,not_lt.mpr e]
        · simpa [late,e,lt_of_not_ge e] using hsmall T i
      _ ≤ k*B := by
        simp only [← sum_filter, sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hb
        exact_mod_cast (card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr ((mem_filter.mp hi).2)) Fin.val_injective.injOn).trans_eq (card_range k)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact (squeeze_zero (fun _ => abs_nonneg _) hbound (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
