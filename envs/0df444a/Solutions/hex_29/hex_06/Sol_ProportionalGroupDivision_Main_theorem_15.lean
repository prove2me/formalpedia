-- Prove2me | solution 1 for ProportionalGroupDivision.Main.theorem_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:25:45.771111+00:00
-- url     : https://prove2.me/submissions/affd5417-d64a-41ef-9f52-fbd18f917067

import Mathlib
open Finset

namespace HADaux

noncomputable def sgn (x y : Bool) : ℝ := if x && y then -1 else 1

noncomputable def H {d : ℕ} (a b : Fin d → Bool) : ℝ := ∏ i, sgn (a i) (b i)

lemma H_symm {d : ℕ} (a b : Fin d → Bool) : H a b = H b a := by
  unfold H sgn; congr 1; ext i; rw [Bool.and_comm]

lemma H_zero {d : ℕ} (b : Fin d → Bool) : H (fun _ => false) b = 1 := by
  unfold H sgn; simp

lemma H_pm {d : ℕ} (a b : Fin d → Bool) : H a b = 1 ∨ H a b = -1 := by
  unfold H
  refine Finset.prod_induction _ (fun x => x = 1 ∨ x = -1) ?_ ?_ ?_
  · rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  · left; rfl
  · intro i _; unfold sgn; split_ifs <;> simp

lemma H_orth {d : ℕ} (a a' : Fin d → Bool) :
    ∑ b, H a b * H a' b = if a = a' then (2 : ℝ) ^ d else 0 := by
  have h1 : ∀ b : Fin d → Bool, H a b * H a' b = ∏ i, (sgn (a i) (b i) * sgn (a' i) (b i)) := by
    intro b; unfold H; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i y => sgn (a i) y * sgn (a' i) y)]
  have h2 : ∀ i, ∑ y, sgn (a i) y * sgn (a' i) y = if a i = a' i then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    unfold sgn
    cases a i <;> cases a' i <;> norm_num
  simp_rw [h2]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ a' i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- key energy inequality -/
lemma key {d : ℕ} (z : (Fin d → Bool) → ℝ) :
    ((2:ℝ) ^ d) / 4 * ∑ b ∈ univ.erase (fun _ => false), z b ^ 2 ≤
      ∑ a, (∑ b, ((1 + H a b) / 2) * z b) ^ 2 := by
  set N : ℝ := (2:ℝ) ^ d with hN
  set o : Fin d → Bool := fun _ => false with ho
  set u : (Fin d → Bool) → ℝ := fun a => ∑ b, H a b * z b with hu
  have hW : ∀ a, ∑ b, ((1 + H a b) / 2) * z b = (u o + u a) / 2 := by
    intro a
    have : u o = ∑ b, z b := by simp [hu, ho, H_zero]
    rw [this]; simp only [hu]; rw [← Finset.sum_add_distrib, Finset.sum_div]
    congr 1; ext b; ring
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = N := by simp [hN]
  have hs1 : ∑ a, u a = N * z o := by
    simp only [hu]
    rw [Finset.sum_comm]
    have : ∀ b, ∑ a, H a b * z b = z b * (if b = o then N else 0) := by
      intro b
      rw [← Finset.sum_mul]
      have : ∑ a, H a b = ∑ a, H b a * H o a := by
        congr 1; ext a; rw [H_symm, H_zero, mul_one]
      rw [this, H_orth]
      by_cases hb : b = o <;> simp [hb, hN, mul_comm]
    simp_rw [this]; simp [mul_comm]
  have hs2 : ∑ a, u a ^ 2 = N * ∑ b, z b ^ 2 := by
    simp only [hu, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b b', ∑ a, H a b * z b * (H a b' * z b') = z b * z b' * (if b = b' then N else 0) := by
      intro b b'
      have : ∀ a, H a b * z b * (H a b' * z b') = z b * z b' * (H b a * H b' a) := by
        intro a; rw [H_symm a b, H_symm a b']; ring
      simp_rw [this]; rw [← Finset.mul_sum, H_orth]
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
    simp_rw [this]
    rw [Finset.mul_sum]; congr 1; ext b
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  have hsplit : ∑ b, z b ^ 2 = z o ^ 2 + ∑ b ∈ univ.erase o, z b ^ 2 := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ o)).symm
  have htot : ∑ a, ((u o + u a) / 2) ^ 2 =
      N / 4 * ((u o + z o) ^ 2 + ∑ b ∈ univ.erase o, z b ^ 2) := by
    have : ∀ a, ((u o + u a) / 2) ^ 2 = (u o ^ 2 + 2 * u o * u a + u a ^ 2) / 4 := by
      intro a; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hsplit]
    ring
  simp_rw [hW]
  rw [htot]
  have hN0 : 0 ≤ N := by positivity
  nlinarith [sq_nonneg (u o + z o), mul_nonneg hN0 (sq_nonneg (u o + z o))]


lemma card_lt_filter (k t : ℕ) (h : t ≤ k) : (Finset.univ.filter (fun j : Fin k => j.val < t)).card = t := by
  have : (Finset.univ.filter (fun j : Fin k => j.val < t)) = (Finset.univ : Finset (Fin t)).map (Fin.castLEEmb h) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨a, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]

lemma quarter (k t N : ℕ) (hk : 2 ≤ k) (h1 : k ≤ 3 * t) (h2 : 2 * t ≤ k) :
    1 / 4 ≤ |(N : ℝ) - (t : ℝ) / k| := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hq1 : (1:ℝ) / 3 ≤ (t:ℝ) / k := by
    rw [div_le_div_iff₀ (by norm_num) hk0]; exact_mod_cast (by omega : 1 * k ≤ t * 3)
  have hq2 : (t:ℝ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hk0 (by norm_num)]; exact_mod_cast (by omega : t * 2 ≤ 1 * k)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [Nat.cast_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [le_abs]; left; linarith

end HADaux

open HADaux in
theorem solution (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ∃ A : Matrix (Fin r) (Fin (r * k)) ℝ, (∀ i g, A i g = 0 ∨ A i g = 1) ∧
      ∀ v : Fin (r * k) → ℝ, (∀ g, v g = 0 ∨ v g = 1) →
        ∃ i : Fin r, Real.sqrt ((r : ℝ) - 1) / 16 ≤ |∑ g, A i g * (v g - 1 / (k : ℝ))| := by
  set d := Nat.log 2 r with hd
  set n := 2 ^ d with hn
  have hnr : n ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hrn : r < 2 * n := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) r
    rw [pow_succ] at this; rw [hn]; linarith
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  let eB : (Fin d → Bool) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hn])
  let ρ : Fin r ≃ (Fin d → Bool) ⊕ Fin (r - n) :=
    (finCongr (by omega : r = n + (r - n))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eB.symm (Equiv.refl _)))
  let κ : Fin (r * k) ≃ ((Fin d → Bool) ⊕ Fin (r - n)) × Fin k :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr ρ (Equiv.refl _))
  set t := k / 2 with ht
  let W : (Fin d → Bool) → (Fin d → Bool) → ℝ := fun a b => (1 + H a b) / 2
  let Aux : (Fin d → Bool) ⊕ Fin (r - n) → ((Fin d → Bool) ⊕ Fin (r - n)) × Fin k → ℝ :=
    fun x p => Sum.elim (fun a => Sum.elim (fun b => if p.2.val < t then W a b else 0) (fun _ => 0) p.1)
      (fun _ => 0) x
  have hW01 : ∀ a b, W a b = 0 ∨ W a b = 1 := by
    intro a b; rcases H_pm a b with h | h <;> simp [W, h]
  refine ⟨fun i g => Aux (ρ i) (κ g), ?_, ?_⟩
  · intro i g
    simp only [Aux]
    rcases ρ i with a | c
    · rcases (κ g).1 with b | c'
      · simp only [Sum.elim_inl]; split_ifs
        · exact hW01 a b
        · left; rfl
      · simp
    · simp
  · intro v hv
    by_contra hcon
    push Not at hcon
    set s := Real.sqrt ((r : ℝ) - 1) / 16 with hs
    -- deviation of row a
    let z : (Fin d → Bool) → ℝ := fun b =>
      ∑ j : Fin k, (if j.val < t then v (κ.symm (Sum.inl b, j)) - 1 / k else 0)
    have hdev : ∀ a, ∑ g, Aux (ρ (ρ.symm (Sum.inl a))) (κ g) * (v g - 1 / (k:ℝ)) = ∑ b, W a b * z b := by
      intro a
      rw [Equiv.apply_symm_apply]
      rw [← Equiv.sum_comp κ.symm]
      simp only [Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      simp only [Aux, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      congr 1; ext b
      simp only [z]; rw [Finset.mul_sum]; congr 1; ext j
      split_ifs <;> ring
    have hz : ∀ b, 1 / 16 ≤ z b ^ 2 := by
      intro b
      have hsplit : z b = (∑ j : Fin k, (if j.val < t ∧ v (κ.symm (Sum.inl b, j)) = 1 then (1:ℝ) else 0))
          - (t : ℝ) / k := by
        have e1 : ∀ j : Fin k, (if j.val < t then v (κ.symm (Sum.inl b, j)) - 1 / k else 0) =
            (if j.val < t ∧ v (κ.symm (Sum.inl b, j)) = 1 then (1:ℝ) else 0) -
              (if j.val < t then (1:ℝ) / k else 0) := by
          intro j
          rcases hv (κ.symm (Sum.inl b, j)) with h | h <;> by_cases hj : j.val < t <;> simp [hj, h]
        simp only [z]; simp_rw [e1]; rw [Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, card_lt_filter k t (by omega), nsmul_eq_mul]
        ring
      rw [hsplit, Finset.sum_boole]
      have := quarter k t ((Finset.univ.filter
        (fun j : Fin k => j.val < t ∧ v (κ.symm (Sum.inl b, j)) = 1)).card) hk (by omega) (by omega)
      have h0 : (0:ℝ) ≤ 1/4 := by norm_num
      have := mul_le_mul this this h0 (abs_nonneg _)
      rw [← sq, ← sq, sq_abs] at this
      linarith
    have hkey := key (d := d) z
    have hlow : ((2:ℝ) ^ d) / 4 * (((2:ℝ) ^ d - 1) / 16) ≤ ∑ a, (∑ b, W a b * z b) ^ 2 := by
      refine le_trans ?_ hkey
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc : ((univ.erase (fun _ => false) : Finset (Fin d → Bool)).card : ℝ) = (2:ℝ) ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        simp [Nat.cast_sub (Nat.one_le_two_pow)]
      calc ((2:ℝ) ^ d - 1) / 16 = ∑ b ∈ univ.erase (fun _ => false), (1:ℝ) / 16 := by
            rw [Finset.sum_const, nsmul_eq_mul, hc]; ring
        _ ≤ _ := Finset.sum_le_sum (fun b _ => hz b)
    have hup : ∑ a, (∑ b, W a b * z b) ^ 2 < ∑ _a : Fin d → Bool, s ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro a _
      have h := hcon (ρ.symm (Sum.inl a))
      rw [hdev a] at h
      have hs0 : 0 ≤ s := by positivity
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hup
    have hcardB : ((Fintype.card (Fin d → Bool)) : ℝ) = (2:ℝ) ^ d := by simp
    rw [hcardB] at hup
    have hs2 : s ^ 2 = ((r:ℝ) - 1) / 256 := by
      have hr1 : (0:ℝ) ≤ (r:ℝ) - 1 := by
        have : (1:ℝ) ≤ r := by exact_mod_cast hr
        linarith
      rw [hs, div_pow, Real.sq_sqrt hr1]
      norm_num
    rw [hs2] at hup
    have hrn' : (r:ℝ) - 1 ≤ 4 * ((2:ℝ) ^ d - 1) := by
      have : (r:ℝ) + 1 ≤ 2 * (2:ℝ) ^ d := by
        have : r + 1 ≤ 2 * n := by omega
        rw [hn] at this; exact_mod_cast this
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ d := one_le_pow₀ (by norm_num)
      linarith
    have hp : (0:ℝ) < (2:ℝ) ^ d := by positivity
    nlinarith
