-- Prove2me | Definitions.hex_91.hex_a7.Def_DetPermanentApprox_RAM_Bits
-- name    : DetPermanentApprox_RAM_Bits
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:42.237245+00:00
-- url     : https://prove2.me/theorems/91a7669c-852e-42fc-8397-fe26c10e97b7
-- title:
--   Bit-length estimates for rational traces
-- statement:
--   Bit-length estimates for rational numbers, in the sense of `rationalLength` of `DetPermanentApprox_Main_Computation` ($\ell(q)=\max(1,\operatorname{size}|\mathrm{num}\,q|)+\max(1,\operatorname{size}\mathrm{den}\,q)$).
--
--   The main facts are:
--
--   1. if $q\cdot D=k$ for an integer $k$ and a positive integer $D$, then $\ell(q)\le\max(1,\operatorname{size}|k|)+\max(1,\operatorname{size}D)$;
--   2. size bounds for sums and products of natural numbers, and the lengths of natural-number casts, $0$ and $1$;
--   3. every entry of an input list has length at most the input length, and the product of the denominators of the entries has size at most the input length;
--   4. every prefix sum of a rational input list has length at most $3\cdot\mathrm{inputLength}+2$.
--
--   These estimates are used to verify `traceBound` for explicit programs.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1 (rational trace bound of §1.1)

import Definitions.hex_90.hex_26.Def_DetPermanentApprox_RAM_Lemmas

namespace DetPermanentApprox.RAM
open DetPermanentApprox.Main (rationalLength inputLength)

/-! ## Bit-length toolkit -/

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self a; have := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

/-- A rational with `q * D = k` (`D > 0`) has length at most `size |k| + size D` (each at least 1). -/
theorem rationalLength_le_of_mul_eq (q : ℚ) (D : ℕ) (hD : 0 < D) (k : ℤ) (hk : q * D = k) :
    rationalLength q ≤ max 1 k.natAbs.size + max 1 D.size := by
  have hq : q = Rat.divInt k D := by
    rw [Rat.divInt_eq_div, ← hk]; push_cast; field_simp
  unfold rationalLength
  have hden : q.den ≤ D := by
    have := Rat.den_dvd k D
    rw [← hq] at this
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
  have hnum : q.num.natAbs ≤ k.natAbs := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hq; simp [hq]
    · have := Rat.num_dvd k (b := (D : ℤ)) (by exact_mod_cast hD.ne')
      rw [← hq] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.2 hk0) (Int.natAbs_dvd_natAbs.2 this)
  have := Nat.size_le_size hden; have := Nat.size_le_size hnum
  omega

theorem rationalLength_natCast (n : ℕ) : rationalLength (n : ℚ) = max 1 n.size + 1 := by
  simp [rationalLength]

theorem rationalLength_natCast_le {n m : ℕ} (h : n ≤ m) :
    rationalLength (n : ℚ) ≤ rationalLength (m : ℚ) := by
  rw [rationalLength_natCast, rationalLength_natCast]
  have := Nat.size_le_size h; omega

theorem rationalLength_zero : rationalLength 0 = 2 := by simp [rationalLength]
theorem rationalLength_one : rationalLength 1 = 2 := by simp [rationalLength]

theorem one_le_rationalLength (q : ℚ) : 2 ≤ rationalLength q := by
  unfold rationalLength; omega

theorem le_inputLength {l : List ℚ} {q : ℚ} (h : q ∈ l) : rationalLength q ≤ inputLength l := by
  unfold inputLength
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := rationalLength) h)
  omega

theorem length_le_inputLength (l : List ℚ) : l.length ≤ inputLength l := by
  unfold inputLength; omega

/-- The product of the denominators of a list. -/
def denProd (l : List ℚ) : ℕ := (l.map Rat.den).prod

theorem denProd_pos (l : List ℚ) : 0 < denProd l := by
  unfold denProd
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; norm_num
  | cons x l ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos x.den_pos ih

theorem den_dvd_denProd {l : List ℚ} {x : ℚ} (h : x ∈ l) : x.den ∣ denProd l :=
  List.dvd_prod (List.mem_map_of_mem h)

theorem size_denProd_le (l : List ℚ) : (denProd l).size ≤ (l.map rationalLength).sum + 1 := by
  unfold denProd
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (size_mul_le _ _).trans ?_
    have : x.den.size ≤ rationalLength x := by unfold rationalLength; omega
    omega

/-- Every element times the denominator product is an integer. -/
theorem mul_denProd_int {l : List ℚ} {x : ℚ} (h : x ∈ l) :
    ∃ k : ℤ, x * denProd l = k ∧ k.natAbs ≤ x.num.natAbs * denProd l := by
  obtain ⟨c, hc⟩ := den_dvd_denProd h
  refine ⟨x.num * c, ?_, ?_⟩
  · rw [hc]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  · rw [hc, Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ x.den_pos)

/-- Partial sums of a list of rationals: bit length at most `3 · inputLength + 2`. -/
theorem rationalLength_take_sum (l : List ℚ) (j : ℕ) :
    rationalLength (l.take j).sum ≤ 3 * inputLength l + 2 := by
  set D := denProd l
  set M := (l.map (fun x => x.num.natAbs)).sum
  have key : ∀ l' : List ℚ, (∀ x ∈ l', x ∈ l) →
      ∃ k : ℤ, l'.sum * D = k ∧ k.natAbs ≤ (l'.map (fun x => x.num.natAbs)).sum * D := by
    intro l' hl'
    induction l' with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons x l' ih =>
      obtain ⟨k, hk, hkb⟩ := ih (fun y hy => hl' y (List.mem_cons_of_mem _ hy))
      obtain ⟨k', hk', hkb'⟩ := mul_denProd_int (hl' x List.mem_cons_self)
      refine ⟨k' + k, ?_, ?_⟩
      · simp only [List.sum_cons, add_mul, hk]
        rw [show ((D : ℕ) : ℚ) = ((denProd l : ℕ) : ℚ) from rfl, hk']; push_cast; ring
      · simp only [List.map_cons, List.sum_cons, add_mul]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hkb' hkb)
  obtain ⟨k, hk, hkb⟩ := key (l.take j) (fun x hx => List.mem_of_mem_take hx)
  have hM : ((l.take j).map (fun x => x.num.natAbs)).sum ≤ M := by
    have := List.Sublist.sum_le_sum (l₁ := (l.take j).map (fun x => x.num.natAbs))
      (l₂ := l.map (fun x => x.num.natAbs)) ((List.take_sublist j l).map _) (by simp)
    exact this
  have h1 := rationalLength_le_of_mul_eq _ D (denProd_pos l) k hk
  have hsD : D.size ≤ (l.map rationalLength).sum + 1 := size_denProd_le l
  -- size of M
  have hsM : M.size ≤ inputLength l := by
    have : M < 2 ^ inputLength l := by
      have aux : ∀ l' : List ℚ, (l'.map (fun x => x.num.natAbs)).sum <
          2 ^ (l'.length + (l'.map rationalLength).sum) := by
        intro l'
        induction l' with
        | nil => simp
        | cons x l' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx : x.num.natAbs < 2 ^ rationalLength x := by
            have := Nat.lt_size_self x.num.natAbs
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
              (by unfold rationalLength; omega))
          have e : 2 ^ (l'.length + 1 + (rationalLength x + (l'.map rationalLength).sum)) =
              2 * 2 ^ rationalLength x * 2 ^ (l'.length + (l'.map rationalLength).sum) := by
            rw [← pow_succ', ← pow_add]; congr 1; ring
          rw [e]
          have h2 : 1 ≤ 2 ^ (l'.length + (l'.map rationalLength).sum) := Nat.one_le_two_pow
          have h3 : 1 ≤ 2 ^ rationalLength x := Nat.one_le_two_pow
          nlinarith
      exact aux l
    exact Nat.size_le.2 this
  have hk2 : k.natAbs.size ≤ inputLength l + inputLength l + 1 := by
    have := Nat.size_le_size (hkb.trans (Nat.mul_le_mul_right D hM))
    refine this.trans ((size_mul_le _ _).trans ?_)
    have : (l.map rationalLength).sum ≤ inputLength l := by unfold inputLength; omega
    omega
  have : (l.map rationalLength).sum ≤ inputLength l := by unfold inputLength; omega
  omega

end DetPermanentApprox.RAM


