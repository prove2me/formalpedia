-- Prove2me | solution 1 for LefebvreVariations.erdos_turan_bounded_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:42:22.764133+00:00
-- url     : https://prove2.me/submissions/cf43e8fa-0808-4430-b56f-b28b739c2743

import Mathlib

/-!
Informal proof. Suppose `A` is a basis of order 2 with `r(n) ≤ 5` for all `n`, where `r(n)` counts
ordered pairs `(a, b) ∈ A × A` with `a + b = n`. Then `1 ≤ r(n) ≤ 5` for every `n`, and `r(n)`
depends only on which of `0, …, n` lie in `A`.

Encode the prefix `A ∩ [0, m)` as `X_m = ∑_{i < m, i ∈ A} B^i` with `B = 65536`. Then
`X_{m+1}^2 = ∑_{i, j ≤ m, i, j ∈ A} B^(i+j)`, and its base-`B` digit at position `m` is `r(m)`:
the terms with `i + j < m` sum to less than `B^m` (at most `(m+1)^2 < B` terms, each `≤ B^(m-1)`),
the terms with `i + j > m` are multiples of `B^(m+1)`, and `r(m) < B`.

`etDead k X P` searches all `k`-bit extensions of a prefix, pruning a branch as soon as the new
digit leaves `[1, 5]`; the kernel checks `etDead 71 0 1 = true` (no prefix of length 71 survives).
The prefix of `A` survives every step, so `etDead 71 X_0 B^0 = false`: contradiction.
-/

def etOk (S P : ℕ) : Bool := Nat.ble 1 (S / P % 65536) && Nat.ble (S / P % 65536) 5

/-- `true` when no extension of the prefix `X` (next position `P = B^m`) by `k` more bits keeps
every new digit in `[1, 5]`. -/
def etDead (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih X P => (!etOk (X * X) P || ih X (P * 65536)) &&
      (!etOk ((X + P) * (X + P)) P || ih (X + P) (P * 65536))) k

theorem etDead_71 : etDead 71 0 1 = true := by decide +kernel

theorem etDead_succ (k X P : ℕ) : etDead (k + 1) X P =
    ((!etOk (X * X) P || etDead k X (P * 65536)) &&
      (!etOk ((X + P) * (X + P)) P || etDead k (X + P) (P * 65536))) := rfl

section ET

variable (A : Set ℕ) [DecidablePred (· ∈ A)]

/-- The prefix `A ∩ [0, m)` in base `65536`. -/
def etX (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, if i ∈ A then 65536 ^ i else 0

theorem etX_succ (m : ℕ) : etX A (m + 1) = etX A m + if m ∈ A then 65536 ^ m else 0 := by
  unfold etX; rw [Finset.sum_range_succ]

/-- The path of `A` survives the search. -/
theorem etDead_path (N : ℕ) (hok : ∀ m, m < N → etOk (etX A (m + 1) * etX A (m + 1)) (65536 ^ m) = true) :
    ∀ k m, m + k ≤ N → etDead k (etX A m) (65536 ^ m) = false := by
  intro k
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    rw [etDead_succ]
    have h1 := hok m (by omega)
    have h2 := ih (m + 1) (by omega)
    rw [etX_succ, pow_succ] at h2
    rw [etX_succ] at h1
    by_cases hmA : m ∈ A
    · simp only [hmA, if_true] at h1 h2
      simp [h1, h2]
    · simp only [hmA, if_false, add_zero] at h1 h2
      simp [h1, h2]

/-- The digit of `X_{m+1}^2` at position `m` is the number of ordered pairs in `A` summing to `m`. -/
theorem etX_digit (m : ℕ) (hm : m < 200) :
    etX A (m + 1) * etX A (m + 1) / 65536 ^ m % 65536 =
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = m)).card := by
  set S := Finset.range (m + 1) ×ˢ Finset.range (m + 1) with hS
  set f : ℕ × ℕ → ℕ := fun p => (if p.1 ∈ A then 65536 ^ p.1 else 0) *
    (if p.2 ∈ A then 65536 ^ p.2 else 0) with hf
  have hsq : etX A (m + 1) * etX A (m + 1) = ∑ p ∈ S, f p := by
    unfold etX; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set r := (S.filter (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = m)).card with hr
  set Lo := ∑ p ∈ S.filter (fun p => p.1 + p.2 < m), f p with hLo
  set Hi := ∑ p ∈ S.filter (fun p => ¬ p.1 + p.2 < m ∧ ¬ p.1 + p.2 = m), f p with hHi
  have hsplit : ∑ p ∈ S, f p = Lo + 65536 ^ m * r + Hi := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < m)]
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 + p.2 < m))
      (fun p => p.1 + p.2 = m)]
    rw [Finset.filter_filter, Finset.filter_filter, add_assoc]
    congr 2
    rw [hr, Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 + p.2 = m
    · by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;>
        simp [hf, ha, hb, h1, ← pow_add]
    · simp [h1]
  have hHi : 65536 ^ (m + 1) ∣ Hi := by
    apply Finset.dvd_sum
    intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [hf]
    split_ifs
    · rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    all_goals simp
  have hcard : S.card = (m + 1) * (m + 1) := by
    rw [hS, Finset.card_product, Finset.card_range]
  have hLo_lt : Lo < 65536 ^ m := by
    have hb : 65536 * Lo ≤ (m + 1) * (m + 1) * 65536 ^ m := by
      rw [hLo, Finset.mul_sum]
      calc ∑ p ∈ S.filter (fun p => p.1 + p.2 < m), 65536 * f p
          ≤ ∑ p ∈ S.filter (fun p => p.1 + p.2 < m), 65536 ^ m := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Finset.mem_filter] at hp
            simp only [hf]
            split_ifs
            · rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            all_goals simp
        _ = (S.filter (fun p => p.1 + p.2 < m)).card * 65536 ^ m := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (m + 1) * (m + 1) * 65536 ^ m := by
            apply Nat.mul_le_mul_right
            rw [← hcard]; exact Finset.card_filter_le _ _
    have hm2 : (m + 1) * (m + 1) < 65536 := by nlinarith
    have hpos : 0 < 65536 ^ m := by positivity
    nlinarith
  have hr_lt : r < 65536 := by
    have : r ≤ (m + 1) * (m + 1) := by rw [hr, ← hcard]; exact Finset.card_filter_le _ _
    nlinarith
  obtain ⟨H, hH⟩ := hHi
  rw [hsq, hsplit, hH, pow_succ,
    show Lo + 65536 ^ m * r + 65536 ^ m * 65536 * H = Lo + 65536 ^ m * (r + 65536 * H) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hLo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]

end ET

theorem solution (A : Set ℕ)
    (hA : ∀ n : ℕ, {(a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ a + b = n}.ncard ≤ 5) :
    ¬ (∀ n : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a + b = n) := by
  classical
  intro hbasis
  have hset : ∀ m, {(a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ a + b = m} =
      ↑((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = m)) := by
    intro m
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨ha, hb, hab⟩; exact ⟨⟨by omega, by omega⟩, ha, hb, hab⟩
    · rintro ⟨_, h⟩; exact h
  have hok : ∀ m, m < 71 → etOk (etX A (m + 1) * etX A (m + 1)) (65536 ^ m) = true := by
    intro m hm
    unfold etOk
    rw [etX_digit A m (by omega)]
    have h5 := hA m
    rw [hset m, Set.ncard_coe_finset] at h5
    obtain ⟨a, b, ha, hb, hab⟩ := hbasis m
    have h1 : 0 < ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = m)).card :=
      Finset.card_pos.2 ⟨(a, b), by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, ha, hb, hab⟩⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]
    omega
  have h := etDead_path A 71 hok 71 0 (by omega)
  have h0 : etX A 0 = 0 := by simp [etX]
  rw [h0, pow_zero, etDead_71] at h
  exact Bool.noConfusion h
