-- Prove2me | solution 1 for RandRegSparse.cm_no_big_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:12.161487+00:00
-- url     : https://prove2.me/submissions/6141718d-9b87-4711-81da-963d31e60f22

import Mathlib
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

-- ===== PairArith =====

namespace RandRegSparse.PairArith

lemma pow_succ_ge (x : ℝ) (hx : 0 ≤ x) : ∀ n : ℕ, x ^ (n + 1) + (n + 1) * x ^ n ≤ (x + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_succ_ge x hx n
    have h1 : 0 ≤ x ^ n := pow_nonneg hx n
    calc x ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * x ^ (n + 1)
        ≤ (x + 1) * (x ^ (n + 1) + (n + 1) * x ^ n) := by
          push_cast; ring_nf; nlinarith [pow_nonneg hx (n+1)]
      _ ≤ (x + 1) * (x + 1) ^ (n + 1) := by gcongr
      _ = (x + 1) ^ (n + 1 + 1) := by ring

/-- `a(m,i) = (c m²)^i / i!`. -/
noncomputable def a (c : ℝ) (m : ℕ) (i : ℕ) : ℝ := (c * (m : ℝ) ^ 2) ^ i / (i.factorial : ℝ)

lemma a_nonneg {c : ℝ} (hc : 0 ≤ c) (m i : ℕ) : 0 ≤ a c m i := by
  unfold a; positivity

lemma a_mono {c : ℝ} (hc : 0 ≤ c) {m m' : ℕ} (h : m ≤ m') (i : ℕ) : a c m i ≤ a c m' i := by
  unfold a; gcongr

/-- `a(j+1,i+1) + 2c(j+1) a(j,i) ≤ a(j+2,i+1)`. -/
lemma a_step {c : ℝ} (hc : 0 ≤ c) (j i : ℕ) :
    a c (j + 1) (i + 1) + 2 * c * (j + 1) * a c j i ≤ a c (j + 2) (i + 1) := by
  unfold a
  have hx : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have key := pow_succ_ge ((j : ℝ) + 1) (by positivity) (2 * i + 1)
  have h2 : ((j : ℝ) + 1) * (j : ℝ) ^ (2 * i) ≤ ((j : ℝ) + 1) ^ (2 * i + 1) := by
    rw [pow_succ']; gcongr; linarith
  have hf : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by push_cast [Nat.factorial_succ]; ring
  have hfpos : (0 : ℝ) < i.factorial := by positivity
  rw [hf]
  push_cast
  have e1 : (c * ((j : ℝ) + 1) ^ 2) ^ (i + 1) = c ^ (i + 1) * ((j : ℝ) + 1) ^ (2 * i + 2) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  have e2 : (c * (j : ℝ) ^ 2) ^ i = c ^ i * (j : ℝ) ^ (2 * i) := by rw [mul_pow, ← pow_mul]
  have e3 : (c * ((j : ℝ) + 2) ^ 2) ^ (i + 1) = c ^ (i + 1) * ((j : ℝ) + 2) ^ (2 * i + 2) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [e1, e2, e3]
  have hkey : ((j : ℝ) + 1) ^ (2 * i + 2) + 2 * (i + 1) * (((j : ℝ) + 1) * (j : ℝ) ^ (2 * i)) ≤
      ((j : ℝ) + 2) ^ (2 * i + 2) := by
    have k2 : ((j : ℝ) + 1) ^ (2 * i + 2) + (2 * i + 2) * ((j : ℝ) + 1) ^ (2 * i + 1) ≤
        ((j : ℝ) + 2) ^ (2 * i + 2) := by
      have := key; push_cast at this
      have e : (j : ℝ) + 1 + 1 = j + 2 := by ring
      rw [e] at this; convert this using 2; ring
    have : 2 * ((i : ℝ) + 1) * (((j : ℝ) + 1) * (j : ℝ) ^ (2 * i)) ≤
        (2 * i + 2) * ((j : ℝ) + 1) ^ (2 * i + 1) := by
      rw [show (2 * (i : ℝ) + 2) = 2 * (i + 1) by ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  rw [← sub_nonneg]
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  have hfa : (i.factorial : ℝ) ≠ 0 := by positivity
  have hD : (0 : ℝ) < (i + 1) * i.factorial := by positivity
  set X := ((j : ℝ) + 2) ^ (2 * i + 2)
  set Y := ((j : ℝ) + 1) ^ (2 * i + 2)
  set Z := ((j : ℝ) + 1) * (j : ℝ) ^ (2 * i)
  have hZ : 2 * c * ((j : ℝ) + 1) * (c ^ i * (j : ℝ) ^ (2 * i) / i.factorial) =
      c ^ (i + 1) * (2 * (i + 1) * Z) / ((i + 1) * i.factorial) := by
    simp only [Z]; field_simp; ring
  rw [hZ, ← add_div, ← sub_div]
  apply div_nonneg _ hD.le
  rw [← mul_add, ← mul_sub]
  apply mul_nonneg (pow_nonneg hc _); linarith

/-- The bound function `F(m,k,i) = C(m,k) (σ/τ)^k τ^m a(m,i)`. -/
noncomputable def F (σ τ c : ℝ) (m k i : ℕ) : ℝ :=
  (m.choose k : ℝ) * (σ / τ) ^ k * τ ^ m * a c m i

lemma F_nonneg {σ τ c : ℝ} (hσ : 0 ≤ σ) (hτ : 0 < τ) (hc : 0 ≤ c) (m k i : ℕ) :
    0 ≤ F σ τ c m k i := by
  unfold F; have := a_nonneg hc m i; positivity

lemma rec_ineq (ρ σ τ c N' : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hτ : 0 < τ) (hN' : 0 < N')
    (hc0 : 0 ≤ c) (hc : 1 ≤ c * (2 * N' * τ ^ 2)) (m' k i : ℕ)
    (hm : (ρ + σ) * τ + (m' + 1) / N' ≤ τ ^ 2) :
    ρ * F σ τ c m' k i + σ * F σ τ c m' (k - 1) i + (m' / N') * F σ τ c (m' - 1) k (i - 1) ≤
      F σ τ c (m' + 1) k i := by
  have hρτ : ρ + σ ≤ τ := by
    by_contra h; push_neg at h
    have : τ * τ < (ρ + σ) * τ := mul_lt_mul_of_pos_right h hτ
    have : 0 ≤ ((m' : ℝ) + 1) / N' := by positivity
    nlinarith
  set t := σ / τ with ht
  have hσt : σ = t * τ := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by positivity
  have hinv : 1 / N' ≤ 2 * c * τ ^ 2 := by rw [div_le_iff₀ hN']; linarith
  unfold F
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- k = 0
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.zero_sub]
    rcases m' with _ | j
    · simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, pow_zero, mul_one, zero_add, pow_one]
      have := a_nonneg hc0 0 i
      have : a c 0 i ≤ a c 1 i := a_mono hc0 (by norm_num) i
      nlinarith
    · simp only [Nat.add_sub_cancel]
      rcases i with _ | i'
      · simp only [a, pow_zero, Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        have e : ((j + 1 : ℕ) : ℝ) / N' * τ ^ j = τ ^ j * (((j : ℝ) + 1) / N') := by push_cast; ring
        rw [e]
        have : τ ^ j * (((j : ℝ) + 1) / N') ≤ τ ^ j * (τ ^ 2 - (ρ + σ) * τ) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hτ.le j)
          have : ((j : ℝ) + 1) / N' ≤ ((j : ℝ) + 1 + 1) / N' :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          push_cast at hm; linarith
        have e2 : τ ^ (j + 1 + 1) = τ ^ j * τ ^ 2 := by ring
        have e3 : τ ^ (j + 1) = τ ^ j * τ := by ring
        rw [e2, e3]; nlinarith [pow_nonneg hτ.le j]
      · simp only [Nat.add_sub_cancel]
        have h1 := a_step hc0 j i'
        have ha1 := a_nonneg hc0 (j + 1) (i' + 1)
        have ha2 := a_nonneg hc0 j i'
        have e : ((j + 1 : ℕ) : ℝ) / N' * (τ ^ j * a c j i') ≤
            2 * c * (j + 1) * a c j i' * τ ^ (j + 2) := by
          have : ((j + 1 : ℕ) : ℝ) / N' = ((j : ℝ) + 1) * (1 / N') := by push_cast; ring
          rw [this]
          calc ((j : ℝ) + 1) * (1 / N') * (τ ^ j * a c j i')
              ≤ ((j : ℝ) + 1) * (2 * c * τ ^ 2) * (τ ^ j * a c j i') := by gcongr
            _ = 2 * c * (j + 1) * a c j i' * τ ^ (j + 2) := by ring
        have e2 : (ρ + σ) * (τ ^ (j + 1) * a c (j + 1) (i' + 1)) ≤
            τ ^ (j + 2) * a c (j + 1) (i' + 1) := by
          have : τ ^ (j + 2) = τ * τ ^ (j + 1) := by ring
          rw [this, ← mul_assoc]; gcongr
        have e3 : τ ^ (j + 2) * (a c (j + 1) (i' + 1) + 2 * c * (j + 1) * a c j i') ≤
            τ ^ (j + 2) * a c (j + 2) (i' + 1) := by gcongr
        calc ρ * (τ ^ (j + 1) * a c (j + 1) (i' + 1)) + σ * (τ ^ (j + 1) * a c (j + 1) (i' + 1)) +
              ((j + 1 : ℕ) : ℝ) / N' * (τ ^ j * a c j i')
            ≤ τ ^ (j + 2) * a c (j + 1) (i' + 1) + 2 * c * (j + 1) * a c j i' * τ ^ (j + 2) := by
              nlinarith
          _ ≤ τ ^ (j + 1 + 1) * a c (j + 1 + 1) (i' + 1) := by
              have : (j + 1 + 1 : ℕ) = j + 2 := rfl
              rw [this]; nlinarith
  · -- k ≥ 1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hσk : σ * t ^ k' = t ^ (k' + 1) * τ := by rw [hσt]; ring
    rcases m' with _ | j
    · -- m' = 0
      simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, Nat.choose_zero_succ,
        Nat.cast_zero, mul_zero, zero_mul]
      rcases k' with _ | k''
      · simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, pow_zero,
          mul_one, pow_one, zero_add] at *
        have : a c 0 i ≤ a c 1 i := a_mono hc0 (by norm_num) i
        have h0 := a_nonneg hc0 0 i
        rw [hσt, mul_div_assoc, div_self hτ.ne', mul_one]
        have : 0 ≤ t * τ := mul_nonneg ht0 hτ.le
        nlinarith
      · simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, mul_zero]
        have := F_nonneg hσ hτ hc0 1 (k'' + 1 + 1) i
        unfold F at this; simpa using this
    · simp only [Nat.add_sub_cancel]
      have hC : ((j + 1 + 1).choose (k' + 1) : ℝ) =
          ((j + 1).choose (k' + 1) : ℝ) + ((j + 1).choose k' : ℝ) := by
        rw [Nat.choose_succ_succ' (j + 1) k']; push_cast; ring
      have hCj : ((j.choose (k' + 1)) : ℝ) ≤ ((j + 1).choose (k' + 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_succ j (k' + 1)
      set C1 := ((j + 1).choose (k' + 1) : ℝ)
      set C0 := ((j + 1).choose k' : ℝ)
      set Cj := ((j.choose (k' + 1)) : ℝ)
      have hC1 : 0 ≤ C1 := Nat.cast_nonneg _
      have hC0 : 0 ≤ C0 := Nat.cast_nonneg _
      have hCj0 : 0 ≤ Cj := Nat.cast_nonneg _
      rcases i with _ | i'
      · simp only [a, pow_zero, Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        -- ρ C1 t^{k'+1} τ^{j+1} + σ C0 t^{k'} τ^{j+1} + (j+1)/N' Cj t^{k'+1} τ^j ≤ (C1+C0) t^{k'+1} τ^{j+2}
        rw [hC]
        have hT : 0 ≤ t ^ (k' + 1) * τ ^ j := by positivity
        have h1 : ((j + 1 : ℕ) : ℝ) / N' ≤ τ ^ 2 - ρ * τ := by
          have : ((j + 1 : ℕ) : ℝ) / N' ≤ (((j + 1 : ℕ) : ℝ) + 1) / N' :=
            div_le_div_of_nonneg_right (by linarith) hN'.le
          have : 0 ≤ σ * τ := by positivity
          nlinarith
        have hA : ρ * (C1 * t ^ (k' + 1) * τ ^ (j + 1)) + ((j + 1 : ℕ) : ℝ) / N' *
            (Cj * t ^ (k' + 1) * τ ^ j) ≤ C1 * t ^ (k' + 1) * τ ^ (j + 1 + 1) := by
          have : ((j + 1 : ℕ) : ℝ) / N' * (Cj * t ^ (k' + 1) * τ ^ j) ≤
              (τ ^ 2 - ρ * τ) * (C1 * t ^ (k' + 1) * τ ^ j) := by
            apply mul_le_mul h1 _ (by positivity) (by nlinarith)
            gcongr
          have e1 : C1 * t ^ (k' + 1) * τ ^ (j + 1 + 1) = (C1 * t ^ (k' + 1) * τ ^ j) * τ ^ 2 := by ring
          have e2 : ρ * (C1 * t ^ (k' + 1) * τ ^ (j + 1)) = ρ * τ * (C1 * t ^ (k' + 1) * τ ^ j) := by ring
          rw [e1, e2]; nlinarith
        have hB : σ * (C0 * t ^ k' * τ ^ (j + 1)) = C0 * t ^ (k' + 1) * τ ^ (j + 1 + 1) := by
          rw [show σ * (C0 * t ^ k' * τ ^ (j + 1)) = C0 * (σ * t ^ k') * τ ^ (j + 1) by ring, hσk]
          ring
        nlinarith
      · simp only [Nat.add_sub_cancel]
        have h1 := a_step hc0 j i'
        have ha1 := a_nonneg hc0 (j + 1) (i' + 1)
        have ha2 := a_nonneg hc0 j i'
        set A1 := a c (j + 1) (i' + 1)
        set A0 := a c j i'
        set A2 := a c (j + 1 + 1) (i' + 1)
        have hT : 0 ≤ t ^ (k' + 1) * τ ^ (j + 2) := by positivity
        have hA : ρ * (C1 * t ^ (k' + 1) * τ ^ (j + 1) * A1) ≤ C1 * t ^ (k' + 1) * τ ^ (j + 2) * A1 := by
          have : τ ^ (j + 2) = τ * τ ^ (j + 1) := by ring
          rw [this]
          have : ρ ≤ τ := by linarith
          have : 0 ≤ C1 * t ^ (k' + 1) * τ ^ (j + 1) * A1 := by positivity
          nlinarith
        have hB : σ * (C0 * t ^ k' * τ ^ (j + 1) * A1) = C0 * t ^ (k' + 1) * τ ^ (j + 2) * A1 := by
          rw [show σ * (C0 * t ^ k' * τ ^ (j + 1) * A1) = C0 * (σ * t ^ k') * τ ^ (j + 1) * A1 by ring,
            hσk]
          ring
        have hD : ((j + 1 : ℕ) : ℝ) / N' * (Cj * t ^ (k' + 1) * τ ^ j * A0) ≤
            C1 * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) := by
          have : ((j + 1 : ℕ) : ℝ) / N' = ((j : ℝ) + 1) * (1 / N') := by push_cast; ring
          rw [this]
          calc ((j : ℝ) + 1) * (1 / N') * (Cj * t ^ (k' + 1) * τ ^ j * A0)
              ≤ ((j : ℝ) + 1) * (2 * c * τ ^ 2) * (C1 * t ^ (k' + 1) * τ ^ j * A0) := by
                gcongr
            _ = C1 * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) := by ring
        have hE : (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A1 +
            C1 * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) ≤
            (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A2 := by
          have hc2 : 0 ≤ 2 * c * (j + 1) * A0 := by positivity
          have : C1 * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) ≤
              (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) := by
            gcongr; linarith
          have h3 : (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * (A1 + 2 * c * (j + 1) * A0) ≤
              (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A2 := by
            apply mul_le_mul_of_nonneg_left h1; positivity
          have e : (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * (A1 + 2 * c * (j + 1) * A0) =
              (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A1 +
                (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) := by ring
          linarith
        rw [hC]
        have : τ ^ (j + 1 + 1) = τ ^ (j + 2) := rfl
        rw [this]
        have hsum : C1 * t ^ (k' + 1) * τ ^ (j + 2) * A1 + C0 * t ^ (k' + 1) * τ ^ (j + 2) * A1 =
            (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A1 := by ring
        calc ρ * (C1 * t ^ (k' + 1) * τ ^ (j + 1) * A1) + σ * (C0 * t ^ k' * τ ^ (j + 1) * A1) +
              ((j + 1 : ℕ) : ℝ) / N' * (Cj * t ^ (k' + 1) * τ ^ j * A0)
            ≤ C1 * t ^ (k' + 1) * τ ^ (j + 2) * A1 + C0 * t ^ (k' + 1) * τ ^ (j + 2) * A1 +
              C1 * t ^ (k' + 1) * τ ^ (j + 2) * (2 * c * (j + 1) * A0) := by
                rw [hB]; exact add_le_add (add_le_add hA le_rfl) hD
          _ ≤ (C1 + C0) * t ^ (k' + 1) * τ ^ (j + 2) * A2 := by rw [hsum]; exact hE

end RandRegSparse.PairArith


-- ===== PairCount =====

namespace RandRegSparse.PairCount

open Finset OAI.MatchingSmoothing
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `M` contains the partial pairing `P` (as ordered pairs `x ↦ y`). -/
def Ext (P : Finset (α × α)) (M : Pairing α) : Prop := ∀ q ∈ P, M.1 q.1 = q.2

/-- The support of a partial pairing. -/
def supp (P : Finset (α × α)) : Finset α := P.image Prod.fst ∪ P.image Prod.snd

/-- The number of pairings containing `P`. -/
noncomputable def cntP (P : Finset (α × α)) : ℕ :=
  (univ.filter (fun M : Pairing α => Ext P M)).card

lemma mem_supp_of_mem {P : Finset (α × α)} {q : α × α} (hq : q ∈ P) :
    q.1 ∈ supp P ∧ q.2 ∈ supp P := by
  unfold supp
  exact ⟨mem_union_left _ (mem_image_of_mem _ hq), mem_union_right _ (mem_image_of_mem _ hq)⟩

/-- Uniformity: swapping two free points preserves containment of `P`. -/
lemma cnt_partner_eq (P : Finset (α × α)) (x y y' : α) (hy : y ∉ supp P) (hy' : y' ∉ supp P)
    (hxy : x ≠ y) (hxy' : x ≠ y') :
    (univ.filter (fun M : Pairing α => Ext P M ∧ M.1 x = y)).card =
      (univ.filter (fun M : Pairing α => Ext P M ∧ M.1 x = y')).card := by
  set σ := Equiv.swap y y'
  have hσx : σ x = x := Equiv.swap_apply_of_ne_of_ne hxy hxy'
  have hσs : ∀ z ∈ supp P, σ z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hz)) (fun h => hy' (h ▸ hz))
  have hσinv : σ⁻¹ = σ := Equiv.swap_inv _ _
  refine Finset.card_bij (fun M _ => Pairing.relabel σ M) ?_ ?_ ?_
  · intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [Pairing.relabel_apply, hσinv, hσs _ (mem_supp_of_mem hq).1, hM.1 q hq,
        hσs _ (mem_supp_of_mem hq).2]
    · rw [Pairing.relabel_apply, hσinv, hσx, hM.2]; exact Equiv.swap_apply_left _ _
  · intro M₁ _ M₂ _ h
    have := congrArg (Pairing.relabel σ⁻¹) h
    simpa [← Pairing.relabel_mul] using this
  · intro M hM
    refine ⟨Pairing.relabel σ⁻¹ M, ?_, by simp [← Pairing.relabel_mul]⟩
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    refine ⟨fun q hq => ?_, ?_⟩
    · rw [Pairing.relabel_apply, inv_inv, hσinv, hσs _ (mem_supp_of_mem hq).1, hM.1 q hq,
        hσs _ (mem_supp_of_mem hq).2]
    · rw [Pairing.relabel_apply, inv_inv, hσinv, hσx, hM.2]; exact Equiv.swap_apply_right _ _

/-- If `M ⊇ P` and `x ∉ supp P` then the partner of `x` is not in `supp P`. -/
lemma partner_not_mem_supp {P : Finset (α × α)} {M : Pairing α} (hM : Ext P M) {x : α}
    (hx : x ∉ supp P) : M.1 x ∉ supp P := by
  intro h
  unfold supp at h
  rcases mem_union.1 h with h | h
  · obtain ⟨q, hq, hq1⟩ := mem_image.1 h
    have h1 : M.1 q.1 = q.2 := hM q hq
    have h2 : M.1 (M.1 x) = x := Pairing.partner_partner M x
    rw [← hq1, h1] at h2
    exact hx (h2 ▸ (mem_supp_of_mem hq).2)
  · obtain ⟨q, hq, hq2⟩ := mem_image.1 h
    have h1 : M.1 q.1 = q.2 := hM q hq
    have h2 : M.1 (M.1 x) = x := Pairing.partner_partner M x
    have h3 : M.1 q.2 = q.1 := by rw [← h1, Pairing.partner_partner]
    rw [← hq2, h3] at h2
    exact hx (h2 ▸ (mem_supp_of_mem hq).1)

/-- `#{M ⊇ P} = (#free − 1) · #{M ⊇ P, M x = y}` for any free `x ≠ y`. -/
lemma cntP_eq_mul (P : Finset (α × α)) (x y : α) (hx : x ∉ supp P) (hy : y ∉ supp P)
    (hxy : x ≠ y) :
    cntP P = ((supp P)ᶜ.card - 1) *
      (univ.filter (fun M : Pairing α => Ext P M ∧ M.1 x = y)).card := by
  unfold cntP
  have hpart : univ.filter (fun M : Pairing α => Ext P M) =
      ((supp P)ᶜ.erase x).biUnion
        (fun z => univ.filter (fun M : Pairing α => Ext P M ∧ M.1 x = z)) := by
    ext M
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, mem_compl]
    constructor
    · intro hM
      exact ⟨M.1 x, ⟨fun h => Pairing.partner_ne M x h, partner_not_mem_supp hM hx⟩, hM, rfl⟩
    · rintro ⟨z, _, hM, _⟩; exact hM
  rw [hpart, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => (univ.filter
        (fun M : Pairing α => Ext P M ∧ M.1 x = y)).card)]
    · rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_compl.2 hx)]
    · intro z hz
      simp only [mem_erase, mem_compl] at hz
      exact cnt_partner_eq P x z y hz.2 hy (Ne.symm hz.1) hxy
  · intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro M h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hne (h1.2 ▸ h2.2)


lemma ext_insert (q : α × α) (P : Finset (α × α)) (M : Pairing α) :
    Ext (insert q P) M ↔ M.1 q.1 = q.2 ∧ Ext P M := by
  unfold Ext; simp [Finset.forall_mem_insert]

lemma supp_insert (x y : α) (P : Finset (α × α)) :
    supp (insert (x, y) P) = insert x (insert y (supp P)) := by
  unfold supp; ext z; simp only [image_insert, mem_union, mem_insert]; tauto

/-- One step of sequential revealing: `#{M ⊇ P ∪ {(x,y)}} · (#free − 1) = #{M ⊇ P}`. -/
lemma cntP_insert (P : Finset (α × α)) (x y : α) (hx : x ∉ supp P) (hy : y ∉ supp P)
    (hxy : x ≠ y) :
    (cntP (insert (x, y) P) : ℝ) * (((supp P)ᶜ.card : ℝ) - 1) = cntP P := by
  have h := cntP_eq_mul P x y hx hy hxy
  have h2 : cntP (insert (x, y) P) =
      (univ.filter (fun M : Pairing α => Ext P M ∧ M.1 x = y)).card := by
    unfold cntP; congr 1; ext M; simp [ext_insert, and_comm]
  have h3 : 2 ≤ (supp P)ᶜ.card := by
    have : ({x, y} : Finset α) ⊆ (supp P)ᶜ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simpa
    have := card_le_card this; rwa [card_pair hxy] at this
  rw [h, h2]; push_cast [Nat.cast_sub (by omega : 1 ≤ (supp P)ᶜ.card)]; ring

lemma cntP_insert_le (P : Finset (α × α)) (x y : α) (hx : x ∉ supp P) (hy : y ∉ supp P)
    (hxy : x ≠ y) (N' : ℝ) (hN' : 0 < N') (hle : N' + 1 ≤ ((supp P)ᶜ.card : ℝ)) :
    (cntP (insert (x, y) P) : ℝ) ≤ cntP P / N' := by
  rw [le_div_iff₀ hN', ← cntP_insert P x y hx hy hxy]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

lemma disj_supp_insert {T : Finset α} {P : Finset (α × α)} {x y : α} (h : Disjoint T (supp P))
    (hx : x ∉ T) (hy : y ∉ T) : Disjoint T (supp (insert (x, y) P)) := by
  rw [supp_insert, disjoint_insert_right, disjoint_insert_right]; exact ⟨hx, hy, h⟩


lemma compl_supp_insert_card (P : Finset (α × α)) (x y : α) :
    ((supp P)ᶜ.card : ℝ) ≤ ((supp (insert (x, y) P))ᶜ.card : ℝ) + 2 := by
  have hsub : (supp P)ᶜ ⊆ insert x (insert y (supp (insert (x, y) P))ᶜ) := by
    intro z hz
    rw [mem_compl] at hz
    by_cases hzx : z = x
    · rw [hzx]; exact mem_insert_self _ _
    by_cases hzy : z = y
    · rw [hzy]; exact mem_insert_of_mem (mem_insert_self _ _)
    refine mem_insert_of_mem (mem_insert_of_mem ?_)
    rw [mem_compl, supp_insert]; simp [hzx, hzy, hz]
  have h1 := card_le_card hsub
  have h2 := card_insert_le x (insert y (supp (insert (x, y) P))ᶜ)
  have h3 := card_insert_le y (supp (insert (x, y) P))ᶜ
  have : (supp P)ᶜ.card ≤ (supp (insert (x, y) P))ᶜ.card + 2 := by omega
  exact_mod_cast this

/-- The revealing event: `M ⊇ P`, every point of `B` is matched into `B ∪ F ∪ G`, at least `k`
points of `B` are matched into `G`, and at least `2i` points of `B` are matched inside `B`. -/
noncomputable def Ev (P : Finset (α × α)) (B Fs Gs : Finset α) (k i : ℕ) : Finset (Pairing α) :=
  univ.filter (fun M : Pairing α => Ext P M ∧
    (∀ b ∈ B, M.1 b ∈ B ∨ M.1 b ∈ Fs ∨ M.1 b ∈ Gs) ∧
    k ≤ (B.filter (fun b => M.1 b ∈ Gs)).card ∧
    2 * i ≤ (B.filter (fun b => M.1 b ∈ B)).card)

lemma Ev_sub (P : Finset (α × α)) (B Fs Gs : Finset α) (k i : ℕ) (b : α) (hb : b ∈ B)
    (hFB : Disjoint Fs B) (hGB : Disjoint Gs B) (hFG : Disjoint Fs Gs) :
    Ev P B Fs Gs k i ⊆
      (Fs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i) ∪
      (Gs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i) ∪
      ((B.erase b).biUnion fun y => Ev (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1)) := by
  intro M hM
  simp only [Ev, mem_filter, mem_univ, true_and] at hM
  obtain ⟨hext, hall, hk, hi⟩ := hM
  set y := M.1 b with hy
  have hyb : y ≠ b := Pairing.partner_ne M b
  have hinv : ∀ b', M.1 b' = b → b' = y := fun b' h => by rw [hy, ← h, Pairing.partner_partner]
  have hinj : ∀ b', M.1 b' = y → b' = b := fun b' h => M.1.injective (h.trans hy)
  have hFB' := disjoint_left.1 hFB
  have hGB' := disjoint_left.1 hGB
  have hFG' := disjoint_left.1 hFG
  rcases hall b hb with hyB | hyF | hyG
  · -- internal
    have hyB' : y ∈ B.erase b := mem_erase.2 ⟨hyb, hyB⟩
    refine mem_union_right _ (mem_biUnion.2 ⟨y, hyB', ?_⟩)
    simp only [Ev, mem_filter, mem_univ, true_and]
    refine ⟨(ext_insert _ _ _).2 ⟨rfl, hext⟩, ?_, ?_, ?_⟩
    · intro b' hb'
      simp only [mem_erase] at hb'
      have h1 : M.1 b' ≠ b := fun h => hb'.1 (hinv b' h)
      have h2 : M.1 b' ≠ y := fun h => hb'.2.1 (hinj b' h)
      rcases hall b' hb'.2.2 with h | h | h
      · exact Or.inl (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, h⟩⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · refine le_trans hk (card_le_card ?_)
      intro b' hb'
      simp only [mem_filter] at hb' ⊢
      refine ⟨mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hb'.1⟩⟩, hb'.2⟩
      · intro h; rw [h] at hb'; rw [Pairing.partner_partner] at hb'; exact hGB' hb'.2 hb
      · intro h; rw [h] at hb'; exact hGB' hb'.2 hyB
    · have hsub : B.filter (fun b' => M.1 b' ∈ B) ⊆
          insert b (insert y (((B.erase b).erase y).filter
            (fun b' => M.1 b' ∈ (B.erase b).erase y))) := by
        intro b' hb'
        simp only [mem_filter] at hb'
        by_cases h1 : b' = b
        · rw [h1]; exact mem_insert_self _ _
        by_cases h2 : b' = y
        · rw [h2]; exact mem_insert_of_mem (mem_insert_self _ _)
        refine mem_insert_of_mem (mem_insert_of_mem ?_)
        simp only [mem_filter, mem_erase]
        exact ⟨⟨h2, h1, hb'.1⟩, fun h => h1 (hinj b' h), fun h => h2 (hinv b' h), hb'.2⟩
      have := card_le_card hsub
      have h3 := card_insert_le b (insert y (((B.erase b).erase y).filter
            (fun b' => M.1 b' ∈ (B.erase b).erase y)))
      have h4 := card_insert_le y (((B.erase b).erase y).filter
            (fun b' => M.1 b' ∈ (B.erase b).erase y))
      omega
  · -- into F
    refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨y, hyF, ?_⟩))
    simp only [Ev, mem_filter, mem_univ, true_and]
    refine ⟨(ext_insert _ _ _).2 ⟨rfl, hext⟩, ?_, ?_, ?_⟩
    · intro b' hb'
      simp only [mem_erase] at hb'
      have h1 : M.1 b' ≠ b := fun h => hFB' (hinv b' h ▸ hyF) hb'.2
      have h2 : M.1 b' ≠ y := fun h => hb'.1 (hinj b' h)
      rcases hall b' hb'.2 with h | h | h
      · exact Or.inl (mem_erase.2 ⟨h1, h⟩)
      · exact Or.inr (Or.inl (mem_erase.2 ⟨h2, h⟩))
      · exact Or.inr (Or.inr h)
    · refine le_trans hk (card_le_card ?_)
      intro b' hb'
      simp only [mem_filter] at hb' ⊢
      refine ⟨mem_erase.2 ⟨?_, hb'.1⟩, hb'.2⟩
      intro h; rw [h] at hb'; exact hFG' hyF hb'.2
    · refine le_trans hi (card_le_card ?_)
      intro b' hb'
      simp only [mem_filter] at hb' ⊢
      refine ⟨mem_erase.2 ⟨?_, hb'.1⟩, mem_erase.2 ⟨?_, hb'.2⟩⟩
      · intro h; rw [h] at hb'; exact hFB' hyF hb'.2
      · intro h; exact hFB' (hinv b' h ▸ hyF) hb'.1
  · -- into G
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨y, hyG, ?_⟩))
    simp only [Ev, mem_filter, mem_univ, true_and]
    refine ⟨(ext_insert _ _ _).2 ⟨rfl, hext⟩, ?_, ?_, ?_⟩
    · intro b' hb'
      simp only [mem_erase] at hb'
      have h1 : M.1 b' ≠ b := fun h => hGB' (hinv b' h ▸ hyG) hb'.2
      have h2 : M.1 b' ≠ y := fun h => hb'.1 (hinj b' h)
      rcases hall b' hb'.2 with h | h | h
      · exact Or.inl (mem_erase.2 ⟨h1, h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (mem_erase.2 ⟨h2, h⟩))
    · have hsub : B.filter (fun b' => M.1 b' ∈ Gs) ⊆
          insert b ((B.erase b).filter (fun b' => M.1 b' ∈ Gs.erase y)) := by
        intro b' hb'
        simp only [mem_filter] at hb'
        by_cases h1 : b' = b
        · rw [h1]; exact mem_insert_self _ _
        refine mem_insert_of_mem ?_
        simp only [mem_filter, mem_erase]
        exact ⟨⟨h1, hb'.1⟩, fun h => h1 (hinj b' h), hb'.2⟩
      have := card_le_card hsub
      have h3 := card_insert_le b ((B.erase b).filter (fun b' => M.1 b' ∈ Gs.erase y))
      omega
    · refine le_trans hi (card_le_card ?_)
      intro b' hb'
      simp only [mem_filter] at hb' ⊢
      refine ⟨mem_erase.2 ⟨?_, hb'.1⟩, mem_erase.2 ⟨?_, hb'.2⟩⟩
      · intro h; rw [h] at hb'; exact hGB' hyG hb'.2
      · intro h; exact hGB' (hinv b' h ▸ hyG) hb'.1


lemma Ev_card_le_cntP (P : Finset (α × α)) (B Fs Gs : Finset α) (k i : ℕ) :
    (Ev P B Fs Gs k i).card ≤ cntP P := by
  unfold Ev cntP; apply card_le_card; intro M; simp only [mem_filter, mem_univ, true_and]
  exact fun h => h.1

open RandRegSparse.PairArith in
/-- **Sequential revealing bound.** -/
theorem count_le (ρ σ τ c N' : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hτ : 0 < τ) (hN' : 0 < N')
    (hc0 : 0 ≤ c) (hc : 1 ≤ c * (2 * N' * τ ^ 2)) :
    ∀ (m : ℕ) (P : Finset (α × α)) (B Fs Gs : Finset α) (k i : ℕ), B.card = m →
      (Fs.card : ℝ) ≤ ρ * N' → (Gs.card : ℝ) ≤ σ * N' → (ρ + σ) * τ + m / N' ≤ τ ^ 2 →
      Disjoint B (supp P) → Disjoint Fs (supp P) → Disjoint Gs (supp P) →
      Disjoint Fs B → Disjoint Gs B → Disjoint Fs Gs →
      N' + 2 * m ≤ ((supp P)ᶜ.card : ℝ) →
      ((Ev P B Fs Gs k i).card : ℝ) ≤ cntP P * F σ τ c m k i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P B Fs Gs k i hB hF hG hm hBP hFP hGP hFB hGB hFG hfree
  rcases m with _ | m'
  · rw [card_eq_zero] at hB; subst hB
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [F, a, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero,
          div_one]
        exact_mod_cast Ev_card_le_cntP P ∅ Fs Gs 0 0
      · have : Ev P ∅ Fs Gs 0 i = ∅ := by
          unfold Ev; ext M; simp; omega
        rw [this]; simp only [card_empty, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (F_nonneg hσ hτ hc0 _ _ _)
    · have : Ev P ∅ Fs Gs k i = ∅ := by
        unfold Ev; ext M; simp; omega
      rw [this]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (F_nonneg hσ hτ hc0 _ _ _)
  · obtain ⟨b, hb⟩ : B.Nonempty := by rw [← card_pos, hB]; omega
    have hbP : b ∉ supp P := disjoint_left.1 hBP hb
    have hfree1 : N' + 1 ≤ ((supp P)ᶜ.card : ℝ) := by push_cast at hfree; linarith
    have hcnt : ∀ y, y ∉ supp P → y ≠ b → (cntP (insert (b, y) P) : ℝ) ≤ cntP P / N' :=
      fun y hy hyb => cntP_insert_le P b y hbP hy (Ne.symm hyb) N' hN' hfree1
    have hfree' : ∀ y, N' + 2 * (m' : ℝ) ≤ ((supp (insert (b, y) P))ᶜ.card : ℝ) := by
      intro y; have := compl_supp_insert_card P b y; push_cast at hfree; linarith
    have hm' : (ρ + σ) * τ + (m' : ℝ) / N' ≤ τ ^ 2 := by
      have : (m' : ℝ) / N' ≤ ((m' + 1 : ℕ) : ℝ) / N' :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN'.le
      linarith
    have hBe : (B.erase b).card = m' := by rw [card_erase_of_mem hb, hB]; rfl
    have hFB' := disjoint_left.1 hFB
    have hGB' := disjoint_left.1 hGB
    have hFG' := disjoint_left.1 hFG
    have hFP' := disjoint_left.1 hFP
    have hGP' := disjoint_left.1 hGP
    have hBP' := disjoint_left.1 hBP
    have hFn : ∀ y ∈ Fs, y ≠ b := fun y hy h => hFB' hy (h ▸ hb)
    have hGn : ∀ y ∈ Gs, y ≠ b := fun y hy h => hGB' hy (h ▸ hb)
    set Fm := F σ τ c m' k i
    set Gm := F σ τ c m' (k - 1) i
    set Bm := F σ τ c (m' - 1) k (i - 1)
    have hFm := F_nonneg hσ hτ hc0 m' k i
    have hGm := F_nonneg hσ hτ hc0 m' (k - 1) i
    have hBm := F_nonneg hσ hτ hc0 (m' - 1) k (i - 1)
    have hc0P : (0 : ℝ) ≤ cntP P := Nat.cast_nonneg _
    -- F branch
    have hFbr : ((Fs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i).card : ℝ)
        ≤ ρ * (cntP P * Fm) := by
      calc _ ≤ (∑ y ∈ Fs, ((Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i).card : ℝ)) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ y ∈ Fs, (cntP P / N' * Fm) := by
            apply sum_le_sum; intro y hy
            have hyP : y ∉ supp P := hFP' hy
            have := ih m' (Nat.lt_succ_self _) (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i
              hBe (le_trans (by exact_mod_cast card_erase_le) hF) hG hm'
              (disj_supp_insert (disjoint_of_subset_left (erase_subset _ _) hBP)
                (Finset.notMem_erase _ _) (fun h => hFB' hy (mem_of_mem_erase h)))
              (disj_supp_insert (disjoint_of_subset_left (erase_subset _ _) hFP)
                (fun h => hFB' (mem_of_mem_erase h) hb) (Finset.notMem_erase _ _))
              (disj_supp_insert hGP (fun h => hGB' h hb) (fun h => hFG' hy h))
              (disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hFB))
              (disjoint_of_subset_right (erase_subset _ _) hGB)
              (disjoint_of_subset_left (erase_subset _ _) hFG) (hfree' y)
            calc _ ≤ (cntP (insert (b, y) P) : ℝ) * Fm := this
              _ ≤ cntP P / N' * Fm := mul_le_mul_of_nonneg_right (hcnt y hyP (hFn y hy)) hFm
        _ = Fs.card * (cntP P / N' * Fm) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ρ * N' * (cntP P / N' * Fm) := by
            apply mul_le_mul_of_nonneg_right hF; positivity
        _ = ρ * (cntP P * Fm) := by field_simp
    -- G branch
    have hGbr : ((Gs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i).card : ℝ)
        ≤ σ * (cntP P * Gm) := by
      calc _ ≤ (∑ y ∈ Gs, ((Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i).card : ℝ)) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ y ∈ Gs, (cntP P / N' * Gm) := by
            apply sum_le_sum; intro y hy
            have hyP : y ∉ supp P := hGP' hy
            have := ih m' (Nat.lt_succ_self _) (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i
              hBe hF (le_trans (by exact_mod_cast card_erase_le) hG) hm'
              (disj_supp_insert (disjoint_of_subset_left (erase_subset _ _) hBP)
                (Finset.notMem_erase _ _) (fun h => hGB' hy (mem_of_mem_erase h)))
              (disj_supp_insert hFP (fun h => hFB' h hb) (fun h => hFG' h hy))
              (disj_supp_insert (disjoint_of_subset_left (erase_subset _ _) hGP)
                (fun h => hGB' (mem_of_mem_erase h) hb) (Finset.notMem_erase _ _))
              (disjoint_of_subset_right (erase_subset _ _) hFB)
              (disjoint_of_subset_left (erase_subset _ _) (disjoint_of_subset_right (erase_subset _ _) hGB))
              (disjoint_of_subset_right (erase_subset _ _) hFG) (hfree' y)
            calc _ ≤ (cntP (insert (b, y) P) : ℝ) * Gm := this
              _ ≤ cntP P / N' * Gm := mul_le_mul_of_nonneg_right (hcnt y hyP (hGn y hy)) hGm
        _ = Gs.card * (cntP P / N' * Gm) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ σ * N' * (cntP P / N' * Gm) := by
            apply mul_le_mul_of_nonneg_right hG; positivity
        _ = σ * (cntP P * Gm) := by field_simp
    -- B branch
    have hBbr : (((B.erase b).biUnion fun y =>
          Ev (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1)).card : ℝ)
        ≤ (m' / N') * (cntP P * Bm) := by
      calc _ ≤ (∑ y ∈ B.erase b,
              ((Ev (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1)).card : ℝ)) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ y ∈ B.erase b, (cntP P / N' * Bm) := by
            apply sum_le_sum; intro y hy
            have hyB := mem_of_mem_erase hy
            have hyb := ne_of_mem_erase hy
            have hyP : y ∉ supp P := hBP' hyB
            have hBe2 : ((B.erase b).erase y).card = m' - 1 := by
              rw [card_erase_of_mem hy, hBe]
            have hm'' : (ρ + σ) * τ + ((m' - 1 : ℕ) : ℝ) / N' ≤ τ ^ 2 := by
              have : ((m' - 1 : ℕ) : ℝ) / N' ≤ (m' : ℝ) / N' :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le m' 1) hN'.le
              linarith
            have hfree2 : N' + 2 * ((m' - 1 : ℕ) : ℝ) ≤ ((supp (insert (b, y) P))ᶜ.card : ℝ) := by
              have := hfree' y
              have : ((m' - 1 : ℕ) : ℝ) ≤ m' := by exact_mod_cast Nat.sub_le m' 1
              linarith
            have := ih (m' - 1) (by omega) (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1)
              hBe2 hF hG hm''
              (disj_supp_insert (disjoint_of_subset_left
                  ((erase_subset _ _).trans (erase_subset _ _)) hBP)
                (fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl) (Finset.notMem_erase _ _))
              (disj_supp_insert hFP (fun h => hFB' h hb) (fun h => hFB' h hyB))
              (disj_supp_insert hGP (fun h => hGB' h hb) (fun h => hGB' h hyB))
              (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hFB)
              (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hGB)
              hFG hfree2
            calc _ ≤ (cntP (insert (b, y) P) : ℝ) * Bm := this
              _ ≤ cntP P / N' * Bm := mul_le_mul_of_nonneg_right (hcnt y hyP hyb) hBm
        _ = (B.erase b).card * (cntP P / N' * Bm) := by rw [sum_const, nsmul_eq_mul]
        _ = (m' / N') * (cntP P * Bm) := by rw [hBe]; field_simp
    have hsub := Ev_sub P B Fs Gs k i b hb hFB hGB hFG
    have hcard := card_le_card hsub
    have hu1 := card_union_le
      ((Fs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i) ∪
        (Gs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i))
      ((B.erase b).biUnion fun y => Ev (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1))
    have hu2 := card_union_le
      (Fs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i)
      (Gs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i)
    have hrec := rec_ineq ρ σ τ c N' hρ hσ hτ hN' hc0 hc m' k i (by push_cast at hm; exact hm)
    have hfin : ((Ev P B Fs Gs k i).card : ℝ) ≤
        ρ * (cntP P * Fm) + σ * (cntP P * Gm) + (m' / N') * (cntP P * Bm) := by
      have : ((Ev P B Fs Gs k i).card : ℝ) ≤
          ((Fs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) (Fs.erase y) Gs k i).card : ℝ) +
          ((Gs.biUnion fun y => Ev (insert (b, y) P) (B.erase b) Fs (Gs.erase y) (k - 1) i).card : ℝ) +
          (((B.erase b).biUnion fun y =>
            Ev (insert (b, y) P) ((B.erase b).erase y) Fs Gs k (i - 1)).card : ℝ) := by
        exact_mod_cast hcard.trans (hu1.trans (Nat.add_le_add_right hu2 _))
      linarith
    calc ((Ev P B Fs Gs k i).card : ℝ)
        ≤ cntP P * (ρ * Fm + σ * Gm + (m' / N') * Bm) := by nlinarith
      _ ≤ cntP P * F σ τ c (m' + 1) k i := mul_le_mul_of_nonneg_left hrec hc0P


/-- Avoidance event: `M ⊇ P` and no point of `B` is matched into `A`. -/
noncomputable def Av (P : Finset (α × α)) (A B : Finset α) : Finset (Pairing α) :=
  univ.filter (fun M : Pairing α => Ext P M ∧ ∀ b ∈ B, M.1 b ∉ A)

/-- **Avoidance bound**: `#{M ⊇ P : M(B) ∩ A = ∅} ≤ #{M ⊇ P} (1 − |A|/N)^{⌈|B|/2⌉}`. -/
theorem avoid_le : ∀ (m : ℕ) (P : Finset (α × α)) (A B : Finset α), B.card = m →
    Disjoint A B → Disjoint A (supp P) → Disjoint B (supp P) →
    ((Av P A B).card : ℝ) ≤ cntP P * (1 - (A.card : ℝ) / Fintype.card α) ^ ((m + 1) / 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P A B hB hAB hAP hBP
  set r := 1 - (A.card : ℝ) / Fintype.card α with hr
  have hAle : A.card ≤ Fintype.card α := card_le_univ A
  have hr0 : 0 ≤ r := by
    rw [hr, sub_nonneg]
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
    · rw [h]; simp
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hAle
  have hr1 : r ≤ 1 := by rw [hr]; have : 0 ≤ (A.card : ℝ) / Fintype.card α := by positivity
                         linarith
  rcases m with _ | m'
  · simp only [zero_add, Nat.reduceDiv, pow_zero, mul_one]
    unfold Av cntP; exact_mod_cast card_le_card (fun M => by
      simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1)
  · obtain ⟨b, hb⟩ : B.Nonempty := by rw [← card_pos, hB]; omega
    have hbP : b ∉ supp P := disjoint_left.1 hBP hb
    have hbA : b ∉ A := fun h => disjoint_left.1 hAB h hb
    set Y := (((supp P)ᶜ \ A).erase b) with hY
    have hsub : Av P A B ⊆ Y.biUnion (fun y => Av (insert (b, y) P) A ((B.erase b).erase y)) := by
      intro M hM
      simp only [Av, mem_filter, mem_univ, true_and] at hM
      refine mem_biUnion.2 ⟨M.1 b, ?_, ?_⟩
      · simp only [hY, mem_erase, mem_sdiff, mem_compl]
        exact ⟨Pairing.partner_ne M b, partner_not_mem_supp hM.1 hbP, hM.2 b hb⟩
      · simp only [Av, mem_filter, mem_univ, true_and]
        exact ⟨(ext_insert _ _ _).2 ⟨rfl, hM.1⟩,
          fun b' hb' => hM.2 b' (mem_of_mem_erase (mem_of_mem_erase hb'))⟩
    have hYcard : (Y.card : ℝ) ≤ ((supp P)ᶜ.card : ℝ) - 1 - A.card := by
      have h1 : Y.card = ((supp P)ᶜ \ A).card - 1 := by
        rw [hY, card_erase_of_mem]; simp [hbP, hbA]
      have h2 : ((supp P)ᶜ \ A).card = (supp P)ᶜ.card - A.card := by
        rw [card_sdiff_of_subset]
        intro z hz; rw [mem_compl]; exact disjoint_left.1 hAP hz
      have h3 : A.card + 1 ≤ (supp P)ᶜ.card := by
        have : insert b A ⊆ (supp P)ᶜ := by
          intro z hz; rw [mem_insert] at hz; rw [mem_compl]
          rcases hz with rfl | hz
          · exact hbP
          · exact disjoint_left.1 hAP hz
        have := card_le_card this; rwa [card_insert_of_notMem hbA] at this
      rw [h1, h2]; push_cast [Nat.cast_sub h3, Nat.cast_sub (by omega : 1 ≤ (supp P)ᶜ.card - A.card)]
      push_cast [Nat.cast_sub (by omega : A.card ≤ (supp P)ᶜ.card)]; linarith
    have hterm : ∀ y ∈ Y, ((Av (insert (b, y) P) A ((B.erase b).erase y)).card : ℝ) ≤
        (cntP (insert (b, y) P) : ℝ) * r ^ ((m' + 1 + 1) / 2 - 1) := by
      intro y hy
      simp only [hY, mem_erase, mem_sdiff, mem_compl] at hy
      obtain ⟨hyb, hyP, hyA⟩ := hy
      set B' := (B.erase b).erase y
      have hB'le : B'.card ≤ m' := by
        have := card_erase_le (s := B.erase b) (a := y)
        rw [card_erase_of_mem hb, hB] at this; simpa using this
      have hB'ge : m' - 1 ≤ B'.card := by
        show m' - 1 ≤ ((B.erase b).erase y).card
        have := Finset.pred_card_le_card_erase (s := B.erase b) (a := y)
        rw [card_erase_of_mem hb, hB] at this; exact this
      have := ih B'.card (by omega) (insert (b, y) P) A B' rfl
        (disjoint_of_subset_right ((erase_subset _ _).trans (erase_subset _ _)) hAB)
        (disj_supp_insert hAP hbA hyA)
        (disj_supp_insert (disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _)) hBP)
          (fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl) (Finset.notMem_erase _ _))
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_of_le_one hr0 hr1 (by omega)
    by_cases hYe : Y = ∅
    · rw [hYe] at hsub
      have : Av P A B = ∅ := by simpa using hsub
      rw [this]; simp only [card_empty, Nat.cast_zero]; positivity
    have hYne : Y.Nonempty := nonempty_iff_ne_empty.2 hYe
    have hfree : (2 : ℝ) ≤ (supp P)ᶜ.card := by
      have : (1 : ℝ) ≤ Y.card := by exact_mod_cast hYne.card_pos
      have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      linarith
    have hcntEq : ∀ y ∈ Y, (cntP (insert (b, y) P) : ℝ) = cntP P / (((supp P)ᶜ.card : ℝ) - 1) := by
      intro y hy
      simp only [hY, mem_erase, mem_sdiff, mem_compl] at hy
      rw [eq_div_iff (by linarith)]
      exact cntP_insert P b y hbP hy.2.1 (Ne.symm hy.1)
    have hN : ((supp P)ᶜ.card : ℝ) - 1 ≤ Fintype.card α := by
      have : (supp P)ᶜ.card ≤ Fintype.card α := card_le_univ _
      have : ((supp P)ᶜ.card : ℝ) ≤ Fintype.card α := by exact_mod_cast this
      linarith
    have hfac : (Y.card : ℝ) / (((supp P)ᶜ.card : ℝ) - 1) ≤ r := by
      rw [div_le_iff₀ (by linarith), hr]
      have hN0 : (0 : ℝ) < Fintype.card α := by linarith
      have : (A.card : ℝ) / Fintype.card α * (((supp P)ᶜ.card : ℝ) - 1) ≤ A.card := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
        exact mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      nlinarith
    calc ((Av P A B).card : ℝ)
        ≤ ∑ y ∈ Y, ((Av (insert (b, y) P) A ((B.erase b).erase y)).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ y ∈ Y, (cntP (insert (b, y) P) : ℝ) * r ^ ((m' + 1 + 1) / 2 - 1) := sum_le_sum hterm
      _ = Y.card * (cntP P / (((supp P)ᶜ.card : ℝ) - 1)) * r ^ ((m' + 1 + 1) / 2 - 1) := by
          rw [sum_congr rfl (fun y hy => by rw [hcntEq y hy]), sum_const, nsmul_eq_mul]; ring
      _ = cntP P * (Y.card / (((supp P)ᶜ.card : ℝ) - 1)) * r ^ ((m' + 1 + 1) / 2 - 1) := by ring
      _ ≤ cntP P * r * r ^ ((m' + 1 + 1) / 2 - 1) := by
          gcongr
      _ = cntP P * r ^ ((m' + 1 + 1) / 2) := by
          rw [mul_assoc, ← pow_succ']; congr 2; omega

end RandRegSparse.PairCount


-- ===== Det43 =====

namespace RandRegSparse.T43

open Finset
open scoped Classical

variable {n d : ℕ}

/-- No-big-cut failure: two disjoint sets of size `≥ K` with no configuration edge between them. -/
def CutE (M : AFIsingKS.Matching n d) (K : ℕ) : Prop :=
  ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0

end RandRegSparse.T43


-- ===== Prob43 =====

namespace RandRegSparse.T43

open Finset OAI.MatchingSmoothing RandRegSparse.PairCount RandRegSparse.PairArith
open scoped Classical

variable {n d : ℕ}

/-- The half-edges at a vertex set. -/
def hx (X : Finset (Fin n)) : Finset (Fin n × Fin d) := X ×ˢ univ

lemma mem_hx {X : Finset (Fin n)} {x : Fin n × Fin d} : x ∈ hx X ↔ x.1 ∈ X := by
  simp [hx]

lemma card_hx (X : Finset (Fin n)) : (hx (d := d) X).card = X.card * d := by
  simp [hx, card_product]

lemma disjoint_hx {X Y : Finset (Fin n)} (h : Disjoint X Y) : Disjoint (hx (d := d) X) (hx Y) := by
  rw [disjoint_left]; intro x hx1 hx2; rw [mem_hx] at hx1 hx2
  exact disjoint_left.1 h hx1 hx2

lemma supp_empty' : supp (∅ : Finset ((Fin n × Fin d) × (Fin n × Fin d))) = ∅ := by
  simp [supp]

lemma cntP_empty' : cntP (∅ : Finset ((Fin n × Fin d) × (Fin n × Fin d))) =
    Fintype.card (AFIsingKS.Matching n d) := by
  unfold cntP PairCount.Ext; simp

lemma cmProb_mono {P Q : AFIsingKS.Matching n d → Prop} (h : ∀ M, P M → Q M) :
    AFIsingKS.cmProb P ≤ AFIsingKS.cmProb Q := by
  unfold AFIsingKS.cmProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun M => by simp only [mem_filter, mem_univ, true_and]; exact h M)

lemma cmProb_nonneg (P : AFIsingKS.Matching n d → Prop) : 0 ≤ AFIsingKS.cmProb P := by
  unfold AFIsingKS.cmProb; positivity

lemma cmProb_le_one (P : AFIsingKS.Matching n d → Prop) : AFIsingKS.cmProb P ≤ 1 := by
  unfold AFIsingKS.cmProb
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_univ _

lemma cmProb_le_of_card (P : AFIsingKS.Matching n d → Prop) (A : Finset (AFIsingKS.Matching n d))
    (h : ∀ M, P M → M ∈ A) :
    AFIsingKS.cmProb P ≤ (A.card : ℝ) / Fintype.card (AFIsingKS.Matching n d) := by
  unfold AFIsingKS.cmProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun M hM => h M (by simpa using hM))

lemma cmProb_exists_le {ι : Type*} (s : Finset ι) (P : ι → AFIsingKS.Matching n d → Prop) :
    AFIsingKS.cmProb (fun M => ∃ c ∈ s, P c M) ≤ ∑ c ∈ s, AFIsingKS.cmProb (P c) := by
  unfold AFIsingKS.cmProb
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : univ.filter (fun M => ∃ c ∈ s, P c M) ⊆ s.biUnion (fun c => univ.filter (P c)) := by
    intro M hM; simp only [mem_filter, mem_univ, true_and] at hM
    obtain ⟨c, hc, h⟩ := hM; exact mem_biUnion.2 ⟨c, hc, by simp [h]⟩
  have h2 := (card_le_card this).trans card_biUnion_le
  convert (Nat.cast_le (α := ℝ)).2 h2 using 1
  · congr 2; ext M; simp
  · push_cast; apply sum_congr rfl; intro c _; congr 2

lemma cmProb_or_le (P Q : AFIsingKS.Matching n d → Prop) :
    AFIsingKS.cmProb (fun M => P M ∨ Q M) ≤ AFIsingKS.cmProb P + AFIsingKS.cmProb Q := by
  unfold AFIsingKS.cmProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : univ.filter (fun M => P M ∨ Q M) ⊆ univ.filter P ∪ univ.filter Q := by
    intro M hM; simp only [mem_filter, mem_univ, true_and, mem_union] at hM ⊢; exact hM
  have h2 := (card_le_card this).trans (card_union_le _ _)
  convert (Nat.cast_le (α := ℝ)).2 h2 using 1
  · congr 2; ext M; simp
  · push_cast; congr 3

/-- Probability form of the sequential revealing bound. -/
lemma cmProb_Ev_le (ρ σ τ c N' : ℝ) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hτ : 0 < τ) (hN' : 0 < N')
    (hc0 : 0 ≤ c) (hc : 1 ≤ c * (2 * N' * τ ^ 2)) (B Fs Gs : Finset (Fin n × Fin d)) (k i : ℕ)
    (hF : (Fs.card : ℝ) ≤ ρ * N') (hG : (Gs.card : ℝ) ≤ σ * N')
    (hm : (ρ + σ) * τ + B.card / N' ≤ τ ^ 2)
    (hFB : Disjoint Fs B) (hGB : Disjoint Gs B) (hFG : Disjoint Fs Gs)
    (hfree : N' + 2 * B.card ≤ (n : ℝ) * d) :
    AFIsingKS.cmProb (fun M => M ∈ Ev ∅ B Fs Gs k i) ≤ F σ τ c B.card k i := by
  have h := count_le ρ σ τ c N' hρ hσ hτ hN' hc0 hc B.card ∅ B Fs Gs k i rfl hF hG hm
    (by simp [supp_empty']) (by simp [supp_empty']) (by simp [supp_empty']) hFB hGB hFG
    (by rw [supp_empty']; simpa using hfree)
  rw [cntP_empty'] at h
  refine (cmProb_le_of_card _ (Ev ∅ B Fs Gs k i) (fun M h => h)).trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card (AFIsingKS.Matching n d)) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; exact F_nonneg hσ hτ hc0 _ _ _
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; linarith

/-- Probability form of the avoidance bound. -/
lemma cmProb_Av_le (A B : Finset (Fin n × Fin d)) (hAB : Disjoint A B) :
    AFIsingKS.cmProb (fun M => M ∈ Av ∅ A B) ≤
      (1 - (A.card : ℝ) / (n * d)) ^ ((B.card + 1) / 2) := by
  have h := avoid_le B.card ∅ A B rfl hAB (by simp [supp_empty']) (by simp [supp_empty'])
  rw [cntP_empty'] at h
  have hc : (Fintype.card (Fin n × Fin d) : ℝ) = n * d := by simp
  rw [hc] at h
  refine (cmProb_le_of_card _ (Av ∅ A B) (fun M h => h)).trans ?_
  have hr : 0 ≤ (1 - (A.card : ℝ) / (n * d)) ^ ((B.card + 1) / 2) := by
    apply pow_nonneg
    rw [sub_nonneg]
    rcases Nat.eq_zero_or_pos (n * d) with h0 | h0
    · have : (n : ℝ) * d = 0 := by exact_mod_cast h0
      rw [this]; simp
    · rw [div_le_one (by exact_mod_cast h0)]
      have := card_le_univ A; simp at this; exact_mod_cast this
  rcases Nat.eq_zero_or_pos (Fintype.card (AFIsingKS.Matching n d)) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; exact hr
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; linarith


/-! ### Parameters -/

section params
variable (S : Finset (Fin n)) (K : ℕ)

end params

/-! ### Isolated vertices -/

/-! ### Small components -/

/-! ### Congestion -/

/-! ### Big cuts -/

lemma cut_sub (M : AFIsingKS.Matching n d) (K : ℕ) (h : CutE M K) :
    ∃ X ∈ (univ : Finset (Fin n)).powersetCard K, ∃ Y ∈ (univ : Finset (Fin n)).powersetCard K,
      Disjoint X Y ∧ M ∈ Av ∅ (hx X) (hx Y) := by
  obtain ⟨X₀, Y₀, hXY, hX, hY, h0⟩ := h
  obtain ⟨X, hXX, hXc⟩ := exists_subset_card_eq hX
  obtain ⟨Y, hYY, hYc⟩ := exists_subset_card_eq hY
  refine ⟨X, mem_powersetCard.2 ⟨subset_univ _, hXc⟩, Y, mem_powersetCard.2 ⟨subset_univ _, hYc⟩,
    disjoint_of_subset_left hXX (disjoint_of_subset_right hYY hXY), ?_⟩
  simp only [Av, mem_filter, mem_univ, true_and]
  refine ⟨fun q hq => by simp at hq, ?_⟩
  intro b hb hMb
  rw [mem_hx] at hb hMb
  have : 0 < cmEdgeCount M X₀ Y₀ := by
    unfold cmEdgeCount
    apply card_pos.2
    refine ⟨M.1 b, ?_⟩
    simp only [mem_filter, mem_univ, true_and, Pairing.partner_partner]
    exact ⟨hXX hMb, hYY hb⟩
  omega

lemma cut_prob (K : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => CutE M K) ≤
      (n.choose K : ℝ) ^ 2 * (1 - (K : ℝ) / n) ^ ((K * d + 1) / 2) := by
  refine (cmProb_mono (fun M h => cut_sub M K h)).trans ?_
  refine (cmProb_exists_le _ _).trans ?_
  have hcn : ((univ : Finset (Fin n)).powersetCard K).card = n.choose K := by simp
  have hbound : ∀ X ∈ (univ : Finset (Fin n)).powersetCard K,
      AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        ∃ Y ∈ (univ : Finset (Fin n)).powersetCard K, Disjoint X Y ∧ M ∈ Av ∅ (hx X) (hx Y)) ≤
      (n.choose K : ℝ) * (1 - (K : ℝ) / n) ^ ((K * d + 1) / 2) := by
    intro X hX
    rw [mem_powersetCard] at hX
    refine (cmProb_exists_le _ _).trans ?_
    rw [← hcn, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro Y hY
    rw [mem_powersetCard] at hY
    by_cases hXY : Disjoint X Y
    · refine (cmProb_mono (fun M h => h.2)).trans ((cmProb_Av_le _ _ (disjoint_hx hXY)).trans ?_)
      rw [card_hx, card_hx, hX.2, hY.2]
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have : ((K * d : ℕ) : ℝ) / (n * d) = K / n := by push_cast; field_simp
      rw [this]
    · refine le_trans (le_of_eq ?_) (by
        apply pow_nonneg; rw [sub_nonneg]
        have : K ≤ n := by have := card_le_univ X; simp [hX.2] at this; exact this
        rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast this)
      unfold AFIsingKS.cmProb; simp [hXY]
  refine (sum_le_sum hbound).trans (le_of_eq ?_)
  rw [sum_const, hcn, nsmul_eq_mul]; ring

end RandRegSparse.T43


-- ===== Real43b =====

namespace RandRegSparse.R43

open Finset Real

lemma logsq_div_anti {x y : ℝ} (hx : exp 2 ≤ x) (hxy : x ≤ y) :
    log y ^ 2 / y ≤ log x ^ 2 / x := by
  have hx0 : 0 < x := (exp_pos 2).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have h := log_div_self_rpow_antitoneOn (a := 1 / 2) (by norm_num)
    (show x ∈ Set.Ici (exp (1 / 2 : ℝ)⁻¹) by simp; exact hx)
    (show y ∈ Set.Ici (exp (1 / 2 : ℝ)⁻¹) by simp; linarith) hxy
  simp only at h
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  have hlx : 0 ≤ log x := log_nonneg (by linarith [add_one_le_exp (2:ℝ)])
  have hly : 0 ≤ log y := log_nonneg (by linarith [add_one_le_exp (2:ℝ)])
  have hsx : 0 < sqrt x := sqrt_pos.2 hx0
  have hsy : 0 < sqrt y := sqrt_pos.2 hy0
  have h2 : (log y / sqrt y) ^ 2 ≤ (log x / sqrt x) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rwa [div_pow, div_pow, sq_sqrt hx0.le, sq_sqrt hy0.le] at h2

lemma xexp_anti {b x y : ℝ} (hb : 0 < b) (hx : 1 / b ≤ x) (hxy : x ≤ y) :
    y * exp (-(b * y)) ≤ x * exp (-(b * x)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hbx : 1 ≤ b * x := by rwa [div_le_iff₀ hb, mul_comm] at hx
  have h1 : y ≤ x * exp (b * (y - x)) := by
    have := add_one_le_exp (b * (y - x))
    have : y - x ≤ x * (b * (y - x)) := by nlinarith
    nlinarith
  calc y * exp (-(b * y)) ≤ x * exp (b * (y - x)) * exp (-(b * y)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = x * exp (-(b * x)) := by rw [mul_assoc, ← exp_add]; ring_nf

lemma choose_le_epow (n K : ℕ) (hK : 0 < K) :
    (n.choose K : ℝ) ≤ (exp 1 * n / K) ^ K := by
  have h1 : (n.choose K : ℝ) ≤ (n : ℝ) ^ K / K.factorial := Nat.choose_le_pow_div K n
  have h2 : (K : ℝ) ^ K ≤ exp K * K.factorial := by
    have := Real.pow_div_factorial_le_exp (x := (K : ℝ)) (Nat.cast_nonneg K) K
    rwa [div_le_iff₀ (by positivity)] at this
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  refine h1.trans ?_
  rw [div_pow, mul_pow, ← exp_nat_mul, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (n : ℝ) ^ K * (K : ℝ) ^ K ≤ (n : ℝ) ^ K * (exp K * K.factorial) := by gcongr
    _ = _ := by ring

/-- The cut probability bound is at most `n^{-2}`. -/
lemma R_cut (n K d : ℕ) (D : ℝ) (hD : exp 2 ≤ D) (hDd : D ≤ d) (hDn : D ≤ n)
    (hK : 8 * n * log D / D ≤ K) (hKn : K ≤ n) :
    (n.choose K : ℝ) ^ 2 * (1 - (K : ℝ) / n) ^ ((K * d + 1) / 2) ≤ exp (-(16 * log n ^ 2)) := by
  have hD0 : 0 < D := (exp_pos 2).trans_le hD
  have hn0 : (0 : ℝ) < n := by linarith
  have hlD : 2 ≤ log D := by
    rw [le_log_iff_exp_le hD0]; exact hD
  have hK0' : 0 < 8 * n * log D / D := by positivity
  have hKr : (0 : ℝ) < K := hK0'.trans_le hK
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hKn' : (K : ℝ) ≤ n := by exact_mod_cast hKn
  -- binomial bound
  have hC : (n.choose K : ℝ) ≤ D ^ K := by
    refine (choose_le_epow n K hK0).trans (pow_le_pow_left₀ (by positivity) ?_ K)
    rw [div_le_iff₀ hKr]
    have h8 : 8 * n * log D ≤ K * D := by rwa [div_le_iff₀ hD0] at hK
    have := exp_one_lt_d9
    nlinarith
  -- exponential bound on the avoidance factor
  set m := (K * d + 1) / 2
  have hm : (K : ℝ) * d / 2 ≤ m := by
    have : K * d ≤ 2 * m := by omega
    have : ((K * d : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hA : (1 - (K : ℝ) / n) ^ m ≤ exp (-(K / n * m)) := by
    rw [show -((K : ℝ) / n * m) = m * (-(K / n)) by ring, exp_nat_mul]
    refine pow_le_pow_left₀ ?_ ?_ m
    · rw [sub_nonneg, div_le_one hn0]; exact hKn'
    · have := add_one_le_exp (-((K : ℝ) / n)); linarith
  have hlogpos : 0 ≤ log D := by linarith
  have hKdn : 8 * n * log D ≤ K * d := by
    have h8 : 8 * n * log D ≤ K * D := by rwa [div_le_iff₀ hD0] at hK
    nlinarith
  have hexp1 : 4 * K * log D ≤ K / n * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
    nlinarith
  -- K log D ≥ log n
  have hn2 : exp 2 ≤ (n : ℝ) := hD.trans hDn
  have hln : 2 ≤ log n := by rw [le_log_iff_exp_le hn0]; exact hn2
  have hsq := logsq_div_anti hD hDn
  have hKl : 8 * log n ^ 2 ≤ K * log D := by
    have h1 : 8 * n * log D / D * log D ≤ K * log D := mul_le_mul_of_nonneg_right hK hlogpos
    have h2 : 8 * n * log D / D * log D = 8 * n * (log D ^ 2 / D) := by ring
    have h3 : log n ^ 2 / n * n = log n ^ 2 := by field_simp
    have h4 : 8 * n * (log n ^ 2 / n) ≤ 8 * n * (log D ^ 2 / D) := by gcongr
    nlinarith
  calc (n.choose K : ℝ) ^ 2 * (1 - (K : ℝ) / n) ^ m ≤ (D ^ K) ^ 2 * exp (-(K / n * m)) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) hC 2) hA ?_ (by positivity)
        refine pow_nonneg ?_ m
        rw [sub_nonneg, div_le_one hn0]; exact hKn'
    _ = exp (2 * K * log D) * exp (-(K / n * m)) := by
        rw [← pow_mul, ← rpow_natCast, rpow_def_of_pos hD0]; push_cast; ring_nf
    _ = exp (2 * K * log D - K / n * m) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(16 * log n ^ 2)) := exp_le_exp.2 (by linarith)

/-- The parameter `τ` is at most `Q` once `K/n ≤ κ` and `|S| ≥ (1-η)pn`. -/
lemma R_tau (p Q n s K : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hQ : 1 - p < Q) (hQ1 : Q < 1)
    (hn : 0 < n) (hK0 : 0 ≤ K) (hsn : s ≤ n)
    (hK : K ≤ min ((Q - (1 - p)) / 2 / 12) (min (((Q - (1 - p)) / 2) ^ 2 / 18)
      (min (1 / 8) (p / 10))) * n)
    (hs : (1 - (Q - (1 - p)) / (2 * p)) * p * n ≤ s) :
    (n - s) / (n - 2 * K) + K / (n - 2 * K) + Real.sqrt (K / (n - 2 * K)) ≤ Q ∧
      5 * K ≤ s ∧ 4 * K ≤ n := by
  set g := (Q - (1 - p)) / 2 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  have hgp : g < p / 2 := by rw [hg]; linarith
  have hK1 : K ≤ g / 12 * n := hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
  have hK2 : K ≤ g ^ 2 / 18 * n := hK.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hn.le)
  have hK3 : K ≤ 1 / 8 * n := hK.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hn.le)
  have hK4 : K ≤ p / 10 * n := hK.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hn.le)
  have hs' : (1 - p + g) * n ≥ n - s := by
    have : (1 - g / p) * p * n = p * n - g * n := by field_simp
    have h2 : (1 - (Q - (1 - p)) / (2 * p)) = 1 - g / p := by rw [hg]; field_simp
    rw [h2, this] at hs; nlinarith
  have hn' : 3 / 4 * n ≤ n - 2 * K := by linarith
  have hn'0 : 0 < n - 2 * K := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · have t1 : (n - s) / (n - 2 * K) ≤ 1 - p + g + g / 3 := by
      rw [div_le_iff₀ hn'0]
      have : 1 - p + g + g / 3 ≤ 1 := by linarith
      nlinarith
    have t2 : K / (n - 2 * K) ≤ g / 6 := by
      rw [div_le_iff₀ hn'0]; nlinarith
    have t3 : Real.sqrt (K / (n - 2 * K)) ≤ g / 3 := by
      rw [Real.sqrt_le_left (by linarith), div_le_iff₀ hn'0]; nlinarith
    linarith
  · have : p * n / 2 ≤ s := by
      have : (1 - (Q - (1 - p)) / (2 * p)) * p * n = p * n - g * n := by rw [hg]; field_simp
      nlinarith
    nlinarith

end RandRegSparse.R43


open RandRegSparse in
theorem solution {n d K : ℕ} (hd : Real.exp 2 ≤ (d : ℝ)) (hdn : (d : ℝ) ≤ n)
    (hK : 8 * n * Real.log d / d ≤ (K : ℝ)) (hKn : K ≤ n) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0) ≤
      Real.exp (-(16 * Real.log n ^ 2)) := by
  have hd0 : (1 : ℝ) ≤ d := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hd
  have hd1 : 1 ≤ d := by exact_mod_cast hd0
  have hn1 : 1 ≤ n := by exact_mod_cast (hd0.trans hdn)
  exact (RandRegSparse.T43.cut_prob (n := n) (d := d) K hd1 hn1).trans
    (RandRegSparse.R43.R_cut n K d d hd le_rfl hdn hK hKn)
