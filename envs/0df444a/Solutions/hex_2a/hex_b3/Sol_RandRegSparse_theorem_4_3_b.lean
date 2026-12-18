-- Prove2me | solution 1 for RandRegSparse.theorem_4_3_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:50:05.767922+00:00
-- url     : https://prove2.me/submissions/8c9ccfaa-3bbf-46fa-9b25-4fb6af11e966

import Mathlib
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Theorems.hex_47.hex_18.Thm_BergeMatching_exists_tutte_berge
import Definitions.hex_f9.hex_4b.Def_SparseMatchingDesign_survivalWeight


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



namespace RandRegSparse.T43

open Finset
open scoped Classical

variable {n d : ℕ}

/-- No-big-cut failure: two disjoint sets of size `≥ K` with no configuration edge between them. -/
def CutE (M : AFIsingKS.Matching n d) (K : ℕ) : Prop :=
  ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0

/-- Congestion failure (cf. (4.8)). -/
def CongE (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  ∃ U T : Finset (Fin n), U ⊆ S ∧ T ⊆ S ∧ Disjoint U T ∧ U.card + 1 ≤ T.card ∧ T.card ≤ K ∧
    cmEdgeCount M (S \ T) T = cmEdgeCount M U T ∧ U.card + 1 ≤ cmEdgeCount M U T

/-- Small-component failure (cf. (4.9)): a set `C ⊆ S`, `2 ≤ |C| ≤ K`, closed inside `S`, with an
internal pair. -/
def CompE (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  ∃ C ⊆ S, 2 ≤ C.card ∧ C.card ≤ K ∧
    (∀ x : Fin n × Fin d, x.1 ∈ C → (M.1 x).1 ∈ C ∨ (M.1 x).1 ∉ S) ∧
    ∃ x : Fin n × Fin d, x.1 ∈ C ∧ (M.1 x).1 ∈ C

lemma toGraph_adj (M : AFIsingKS.Matching n d) (u v : Fin n) :
    (AFIsingKS.toGraph M).Adj u v ↔ u ≠ v ∧ ∃ x : Fin n × Fin d, x.1 = u ∧ (M.1 x).1 = v := by
  unfold AFIsingKS.toGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩⟩
    · exact ⟨huv, x, hx1, hx2⟩
    · refine ⟨huv, M.1 x, hx2, ?_⟩
      rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact hx1
  · rintro ⟨huv, x, hx1, hx2⟩; exact ⟨huv, Or.inl ⟨x, hx1, hx2⟩⟩

lemma greedy {ι : Type*} (f : ι → ℕ) (K : ℕ) (hK : 0 < K) (hf : ∀ c, f c < K) :
    ∀ s : Finset ι, K ≤ ∑ c ∈ s, f c → ∃ t ⊆ s, K ≤ ∑ c ∈ t, f c ∧ ∑ c ∈ t, f c < 2 * K := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simp at h; omega
  | insert a s ha ih =>
    intro h
    by_cases hs : K ≤ ∑ c ∈ s, f c
    · obtain ⟨t, hts, ht⟩ := ih hs
      exact ⟨t, hts.trans (subset_insert _ _), ht⟩
    · refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [sum_insert ha]; have := hf a; omega


lemma edgeCount_zero (M : AFIsingKS.Matching n d) (W X Y : Finset (Fin n)) (hY : Y ⊆ W)
    (hXY : Disjoint X Y)
    (hcl : ∀ v ∈ X, ∀ w ∈ W, (AFIsingKS.toGraph M).Adj v w → w ∈ X) :
    cmEdgeCount M X Y = 0 := by
  unfold cmEdgeCount
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨hx1, hx2⟩
  have hne : x.1 ≠ (M.1 x).1 := fun h => disjoint_left.1 hXY hx1 (h ▸ hx2)
  have hadj : (AFIsingKS.toGraph M).Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne, x, rfl, rfl⟩
  exact disjoint_left.1 hXY (hcl _ hx1 _ (hY hx2) hadj) hx2

/-- **Deterministic core of Proposition 4.4.** If the components (classes) of `G[S] − U` are given,
then, unless one of the three bad events occurs, their number is at most `|U| + |I| + 1`. -/
theorem core (M : AFIsingKS.Matching n d) {ι : Type*} [Fintype ι] (S U : Finset (Fin n))
    (hU : U ⊆ S) (K : ℕ) (hK : 2 ≤ K) (hS : 5 * K ≤ S.card)
    (cls : ι → Finset (Fin n)) (hne : ∀ c, (cls c).Nonempty)
    (hdisj : ∀ c c', c ≠ c' → Disjoint (cls c) (cls c'))
    (hsub : ∀ c, cls c ⊆ S \ U) (hcov : ∀ w ∈ S \ U, ∃ c, w ∈ cls c)
    (hclosed : ∀ c, ∀ v ∈ cls c, ∀ w ∈ S \ U, (AFIsingKS.toGraph M).Adj v w → w ∈ cls c)
    (hconn : ∀ c, 2 ≤ (cls c).card → ∃ v ∈ cls c, ∃ w ∈ cls c, (AFIsingKS.toGraph M).Adj v w)
    (hcut : ¬ CutE M K) (hcong : ¬ CongE M S K) (hcomp : ¬ CompE M S K) :
    Fintype.card ι ≤ U.card + (isolatedSet (AFIsingKS.toGraph M) S).card + 1 := by
  set G := AFIsingKS.toGraph M with hG
  set I := isolatedSet G S with hI
  set W := S \ U with hW
  have huniq : ∀ c c' w, w ∈ cls c → w ∈ cls c' → c = c' := by
    intro c c' w h h'; by_contra hcc; exact disjoint_left.1 (hdisj c c' hcc) h h'
  have hWcard : W.card = S.card - U.card := card_sdiff_of_subset hU
  have hUS : U.card ≤ S.card := card_le_card hU
  -- sum of class sizes over a family = size of the union
  have hunion : ∀ t : Finset ι, (t.biUnion cls).card = ∑ c ∈ t, (cls c).card := by
    intro t; rw [card_biUnion]
    intro c _ c' _ h; exact hdisj c c' h
  have hunionW : ∀ t : Finset ι, t.biUnion cls ⊆ W := fun t =>
    biUnion_subset.2 (fun c _ => hsub c)
  have hclosedU : ∀ t : Finset ι, ∀ v ∈ t.biUnion cls, ∀ w ∈ W, G.Adj v w → w ∈ t.biUnion cls := by
    intro t v hv w hw hadj
    obtain ⟨c, hc, hvc⟩ := mem_biUnion.1 hv
    exact mem_biUnion.2 ⟨c, hc, hclosed c v hvc w hw hadj⟩
  have hallW : (univ : Finset ι).biUnion cls = W := by
    apply Subset.antisymm (hunionW _)
    intro w hw; obtain ⟨c, hc⟩ := hcov w hw; exact mem_biUnion.2 ⟨c, mem_univ _, hc⟩
  -- real classes
  set R := (univ : Finset ι).filter (fun c => ¬ ∃ v ∈ I, cls c = {v}) with hR
  have hRc : ((univ : Finset ι).filter (fun c => ∃ v ∈ I, cls c = {v})).card ≤ I.card := by
    apply card_le_card_of_injOn (fun c => (cls c).min' (hne c))
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
      obtain ⟨v, hv, hcv⟩ := hc
      have : (cls c).min' (hne c) = v := by
        have h0 := (cls c).min'_mem (hne c)
        have h1 : (cls c).min' (hne c) ∈ ({v} : Finset (Fin n)) := hcv ▸ h0
        exact mem_singleton.1 h1
      simp only [coe_filter]; rw [this]; exact hv
    · intro c _ c' _ h
      have h' : (cls c).min' (hne c) = (cls c').min' (hne c') := h
      exact huniq c c' _ ((cls c).min'_mem (hne c)) (h' ▸ (cls c').min'_mem (hne c'))
  have hcardι : Fintype.card ι ≤ R.card + I.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun c => ∃ v ∈ I, cls c = {v})
    rw [card_univ] at this; rw [hR]; omega
  by_contra hcon
  have hRU : U.card + 2 ≤ R.card := by omega
  have hRle : R.card ≤ Fintype.card ι := by rw [← card_univ]; exact card_le_card (filter_subset _ _)
  -- Step 1: fewer than 2K classes
  have hι : Fintype.card ι < 2 * K := by
    by_contra h1; push_neg at h1
    set rep : ι → Fin n := fun c => (cls c).min' (hne c)
    have hrep : ∀ c, rep c ∈ cls c := fun c => (cls c).min'_mem (hne c)
    have hrepinj : Function.Injective rep := fun c c' h => huniq c c' _ (hrep c) (h ▸ hrep c')
    set Reps := (univ : Finset ι).image rep
    have hReps : Reps.card = Fintype.card ι := by
      rw [card_image_of_injective _ hrepinj, card_univ]
    obtain ⟨X, hXR, hXc⟩ := exists_subset_card_eq (s := Reps) (n := K) (by omega)
    obtain ⟨Y, hYR, hYc⟩ := exists_subset_card_eq (s := Reps \ X) (n := K)
      (by rw [card_sdiff_of_subset hXR]; omega)
    apply hcut
    refine ⟨X, Y, disjoint_of_subset_right hYR disjoint_sdiff, hXc.ge, hYc.ge, ?_⟩
    unfold cmEdgeCount
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx1, hx2⟩
    obtain ⟨c, -, hc⟩ := mem_image.1 (hXR hx1)
    have hx2' := (mem_sdiff.1 (hYR hx2))
    obtain ⟨c', -, hc'⟩ := mem_image.1 hx2'.1
    have hne' : x.1 ≠ (M.1 x).1 := fun h => hx2'.2 (h ▸ hx1)
    have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
    have h1 : x.1 ∈ cls c := hc ▸ hrep c
    have h2 : (M.1 x).1 ∈ cls c' := hc' ▸ hrep c'
    have h3 := hclosed c _ h1 _ (hsub c' h2) hadj
    have := huniq c c' _ h3 h2
    subst this; exact hne' (hc.symm.trans hc')
  have hWbig : 3 * K + 2 ≤ W.card := by omega
  -- Step 2: a big class
  have hbig : ∃ c₀, K ≤ (cls c₀).card := by
    by_contra h2; push_neg at h2
    have htot : K ≤ ∑ c ∈ (univ : Finset ι), (cls c).card := by
      rw [← hunion, hallW]; omega
    obtain ⟨t, -, ht1, ht2⟩ := greedy (fun c => (cls c).card) K (by omega) h2 univ htot
    apply hcut
    refine ⟨t.biUnion cls, W \ t.biUnion cls, disjoint_sdiff, by rw [hunion]; exact ht1, ?_, ?_⟩
    · rw [card_sdiff_of_subset (hunionW t), hunion]; omega
    · exact edgeCount_zero M W _ _ sdiff_subset disjoint_sdiff (hclosedU t)
  obtain ⟨c₀, hc₀⟩ := hbig
  -- Step 3: the rest is small
  set Y := W \ cls c₀ with hYdef
  have hYsmall : Y.card < K := by
    by_contra h3; push_neg at h3
    apply hcut
    refine ⟨cls c₀, Y, disjoint_sdiff, hc₀, h3, ?_⟩
    exact edgeCount_zero M W _ _ sdiff_subset disjoint_sdiff (hclosed c₀)
  -- Step 4: T
  set R' := R.erase c₀ with hR'
  have hR'card : U.card + 1 ≤ R'.card := by
    have := pred_card_le_card_erase (s := R) (a := c₀); rw [← hR'] at this; omega
  set T := R'.biUnion cls with hT
  have hTY : T ⊆ Y := by
    intro w hw
    obtain ⟨c, hc, hwc⟩ := mem_biUnion.1 hw
    have hcc : c ≠ c₀ := ne_of_mem_erase hc
    exact mem_sdiff.2 ⟨hsub c hwc, fun h => hcc (huniq c c₀ w hwc h)⟩
  have hTW : T ⊆ W := hTY.trans sdiff_subset
  have hTS : T ⊆ S := hTW.trans sdiff_subset
  have hTK : T.card ≤ K := (card_le_card hTY).trans hYsmall.le
  have hTge : R'.card ≤ T.card := by
    rw [hT, hunion]
    calc R'.card = ∑ c ∈ R', 1 := by simp
      _ ≤ ∑ c ∈ R', (cls c).card := sum_le_sum (fun c _ => (hne c).card_pos)
  -- Step 5: each real class other than c₀ has an edge to U
  have hedge : ∀ c ∈ R', ∃ x : Fin n × Fin d, x.1 ∈ U ∧ (M.1 x).1 ∈ cls c := by
    intro c hc
    by_contra hno; push_neg at hno
    have hcR : c ∈ R := mem_of_mem_erase hc
    have hcT : cls c ⊆ T := fun w hw => mem_biUnion.2 ⟨c, hc, hw⟩
    have hclo : ∀ x : Fin n × Fin d, x.1 ∈ cls c → (M.1 x).1 ∈ cls c ∨ (M.1 x).1 ∉ S := by
      intro x hx
      by_cases hwS : (M.1 x).1 ∈ S
      · left
        by_contra hwc
        have hne' : x.1 ≠ (M.1 x).1 := fun h => hwc (h ▸ hx)
        have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
        by_cases hwU : (M.1 x).1 ∈ U
        · apply hno (M.1 x) hwU
          rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact hx
        · exact hwc (hclosed c _ hx _ (mem_sdiff.2 ⟨hwS, hwU⟩) hadj)
      · right; exact hwS
    have hc2 : 2 ≤ (cls c).card := by
      by_contra h2; push_neg at h2
      obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm (by omega) (hne c).card_pos)
      have hvS : v ∈ S := (mem_sdiff.1 (hsub c (hv ▸ mem_singleton_self v))).1
      have hvI : v ∉ I := fun h => (mem_filter.1 hcR).2 ⟨v, h, hv⟩
      simp only [hI, isolatedSet, mem_filter, not_and, not_forall, not_not] at hvI
      obtain ⟨w, hwS, hadj⟩ := hvI hvS
      obtain ⟨hvw, x, hx1, hx2⟩ := (toGraph_adj M _ _).1 hadj
      rcases hclo x (by rw [hx1, hv]; exact mem_singleton_self v) with h | h
      · rw [hv, hx2] at h; exact hvw (mem_singleton.1 h).symm
      · rw [hx2] at h; exact h hwS
    obtain ⟨v, hv, w, hw, hadj⟩ := hconn c hc2
    obtain ⟨-, x, hx1, hx2⟩ := (toGraph_adj M _ _).1 hadj
    apply hcomp
    exact ⟨cls c, (hsub c).trans sdiff_subset, hc2, (card_le_card hcT).trans hTK, hclo,
      x, hx1 ▸ hv, hx2 ▸ hw⟩
  -- Step 6: e(U,T) ≥ |R'|
  have heUT : R'.card ≤ cmEdgeCount M U T := by
    by_cases hR'e : R' = ∅
    · rw [hR'e]; simp
    obtain ⟨c1, hc1⟩ := nonempty_iff_ne_empty.2 hR'e
    haveI : Nonempty (Fin n × Fin d) := ⟨(hedge c1 hc1).choose⟩
    choose! f hf using hedge
    unfold cmEdgeCount
    apply card_le_card_of_injOn f
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(hf c hc).1, mem_biUnion.2 ⟨c, hc, (hf c hc).2⟩⟩
    · intro c hc c' hc' h
      exact huniq c c' _ (hf c hc).2 (h ▸ (hf c' hc').2)
  -- Step 7: e(S \ T, T) = e(U, T)
  have heq : cmEdgeCount M (S \ T) T = cmEdgeCount M U T := by
    unfold cmEdgeCount
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨⟨hxS, hxT⟩, hxT'⟩
      refine ⟨?_, hxT'⟩
      by_contra hxU
      obtain ⟨c₁, hc₁⟩ := hcov x.1 (mem_sdiff.2 ⟨hxS, hxU⟩)
      obtain ⟨c₂, hc₂R, hc₂⟩ := mem_biUnion.1 hxT'
      have hne' : x.1 ≠ (M.1 x).1 := fun h => hxT (h ▸ hxT')
      have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
      have h1 := hclosed c₁ _ hc₁ _ (hTW hxT') hadj
      have := huniq c₁ c₂ _ h1 hc₂
      subst this
      exact hxT (mem_biUnion.2 ⟨c₁, hc₂R, hc₁⟩)
    · rintro ⟨hxU, hxT'⟩
      exact ⟨⟨hU hxU, fun h => (mem_sdiff.1 (hTW h)).2 hxU⟩, hxT'⟩
  apply hcong
  exact ⟨U, T, hU, hTS, disjoint_left.2 (fun u hu hT' => (mem_sdiff.1 (hTW hT')).2 hu),
    by omega, hTK, heq, by omega⟩


lemma le_matchingNumber {V : Type*} [Fintype V] (H : SimpleGraph V) (Mt : H.Subgraph)
    (hMt : Mt.IsMatching) : Mt.edgeSet.ncard ≤ TuranMatching.Clique.matchingNumber H := by
  unfold TuranMatching.Clique.matchingNumber
  apply le_csSup
  · refine ⟨H.edgeSet.ncard, ?_⟩
    rintro m ⟨M', -, rfl⟩
    exact Set.ncard_le_ncard (SimpleGraph.Subgraph.edgeSet_subset M') (Set.toFinite _)
  · exact ⟨Mt, hMt, rfl⟩

/-- **Deterministic matching bound.** Unless a bad event occurs, `G[S]` has a matching missing at
most `|I| + 1` vertices of `S`. -/
theorem det_match (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) (hK : 2 ≤ K)
    (hS : 5 * K ≤ S.card) (hcut : ¬ CutE M K) (hcong : ¬ CongE M S K) (hcomp : ¬ CompE M S K) :
    S.card ≤ 2 * TuranMatching.Clique.matchingNumber
        ((AFIsingKS.toGraph M).induce (S : Set (Fin n))) +
      (isolatedSet (AFIsingKS.toGraph M) S).card + 1 := by
  set G := AFIsingKS.toGraph M with hG
  set H := G.induce (S : Set (Fin n)) with hH
  obtain ⟨Mt, U', hMt, hTB⟩ := BergeMatching.exists_tutte_berge H
  set K' := ((⊤ : H.Subgraph).deleteVerts U').coe with hK'
  have hverts : ∀ s : (S : Set (Fin n)), s ∈ ((⊤ : H.Subgraph).deleteVerts U').verts ↔ s ∉ U' := by
    intro s; simp [SimpleGraph.Subgraph.deleteVerts_verts]
  have hadj : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, K'.Adj a b ↔ G.Adj a.1.1 b.1.1 := by
    intro a b
    have ha := (hverts a.1).1 a.2
    have hb := (hverts b.1).1 b.2
    simp [hK', SimpleGraph.Subgraph.deleteVerts_adj, ha, hb, hH]
  haveI : Fintype K'.ConnectedComponent := Fintype.ofFinite _
  set U : Finset (Fin n) := univ.filter (fun v => v ∈ Subtype.val '' U') with hUdef
  have hUcoe : (U : Set (Fin n)) = Subtype.val '' U' := by ext v; simp [hUdef]
  have hUcard : U.card = U'.ncard := by
    rw [← Set.ncard_coe_finset, hUcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hUS : U ⊆ S := by
    intro v hv
    have : v ∈ Subtype.val '' U' := (mem_filter.1 hv).2
    obtain ⟨s, -, rfl⟩ := this; exact s.2
  have hmemU : ∀ s : (S : Set (Fin n)), s.1 ∈ U ↔ s ∈ U' := by
    intro s; simp only [hUdef, mem_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hts⟩; rwa [Subtype.ext hts] at ht
    · intro h; exact ⟨s, h, rfl⟩
  set cls : K'.ConnectedComponent → Finset (Fin n) := fun c =>
    univ.filter (fun v => ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts,
      a.1.1 = v ∧ K'.connectedComponentMk a = c) with hcls
  have hmemcls : ∀ c v, v ∈ cls c ↔ ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts,
      a.1.1 = v ∧ K'.connectedComponentMk a = c := by
    intro c v; simp [hcls]
  have hvx : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = b.1.1 → a = b := by
    intro a b h; exact Subtype.ext (Subtype.ext h)
  have hmk : ∀ w ∈ S \ U, ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = w := by
    intro w hw
    obtain ⟨hwS, hwU⟩ := mem_sdiff.1 hw
    have hs : (⟨w, hwS⟩ : (S : Set (Fin n))) ∉ U' := fun h => hwU ((hmemU ⟨w, hwS⟩).2 h)
    exact ⟨⟨⟨w, hwS⟩, (hverts _).2 hs⟩, rfl⟩
  have hcore := core M S U hUS K hK hS cls
    (by
      intro c
      obtain ⟨a, rfl⟩ := c.exists_rep
      exact ⟨a.1.1, (hmemcls _ _).2 ⟨a, rfl, rfl⟩⟩)
    (by
      intro c c' hcc
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, hb, rfl⟩ := (hmemcls _ _).1 hv'
      exact hcc (by rw [hvx a b (ha.trans hb.symm)]))
    (by
      intro c v hv
      obtain ⟨a, rfl, -⟩ := (hmemcls _ _).1 hv
      refine mem_sdiff.2 ⟨a.1.2, fun h => ?_⟩
      exact (hverts a.1).1 a.2 ((hmemU a.1).1 h))
    (by
      intro w hw
      obtain ⟨a, rfl⟩ := hmk w hw
      exact ⟨K'.connectedComponentMk a, (hmemcls _ _).2 ⟨a, rfl, rfl⟩⟩)
    (by
      intro c v hv w hw hvw
      obtain ⟨a, rfl, rfl⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, rfl⟩ := hmk w hw
      refine (hmemcls _ _).2 ⟨b, rfl, ?_⟩
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ((hadj a b).2 hvw)).symm)
    (by
      intro c hc
      obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 (by omega : 1 < (cls c).card)
      obtain ⟨a, rfl, hac⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, rfl, hbc⟩ := (hmemcls _ _).1 hw
      have hab : a ≠ b := fun h => hvw (by rw [h])
      have hr : K'.Reachable a b := SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact absurd rfl hab
      | cons h q =>
        rename_i a'
        refine ⟨a.1.1, hv, a'.1.1, (hmemcls _ _).2 ⟨a', rfl, ?_⟩, (hadj _ _).1 h⟩
        rw [← hac]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm)
    hcut hcong hcomp
  have hodd : BergeMatching.oddCount H U' ≤ Fintype.card K'.ConnectedComponent := by
    unfold BergeMatching.oddCount
    rw [← hK', ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hcardS : Nat.card (S : Set (Fin n)) = S.card := by simp
  have hν := le_matchingNumber H Mt hMt
  rw [hcardS] at hTB
  have hcore' : Fintype.card K'.ConnectedComponent ≤ U.card + (isolatedSet G S).card + 1 := hcore
  omega


lemma two_mul_ncard_le {V : Type*} [Fintype V] {G : SimpleGraph V} (Mt : G.Subgraph)
    (h : Mt.IsMatching) : 2 * Mt.edgeSet.ncard ≤ Fintype.card V := by
  have hfib : ∀ e : Mt.edgeSet, (h.toEdge ⁻¹' {e}).ncard = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [h.toEdge_preimage_singleton he]
      apply Set.ncard_pair
      intro huv
      have : u = v := congrArg Subtype.val huv
      exact (Mt.adj_sub he).ne this
  have h1 : Fintype.card Mt.verts = ∑ e : Mt.edgeSet,
      ((univ : Finset Mt.verts).filter (fun v => h.toEdge v = e)).card :=
    card_eq_sum_card_fiberwise (fun v _ => mem_univ _)
  have h2 : ∀ e : Mt.edgeSet,
      ((univ : Finset Mt.verts).filter (fun v => h.toEdge v = e)).card = 2 := by
    intro e
    rw [← hfib e, ← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [sum_congr rfl (fun e _ => h2 e), sum_const, card_univ, smul_eq_mul] at h1
  have h3 : Mt.edgeSet.ncard = Fintype.card Mt.edgeSet := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h4 : Fintype.card Mt.verts ≤ Fintype.card V := Fintype.card_subtype_le _
  rw [h3]; omega

lemma two_mul_matchingNumber_le {V : Type*} [Fintype V] (H : SimpleGraph V) :
    2 * TuranMatching.Clique.matchingNumber H ≤ Fintype.card V := by
  unfold TuranMatching.Clique.matchingNumber
  have hne : ({m | ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} : Set ℕ).Nonempty :=
    ⟨_, ⊥, fun v hv => by simp at hv, rfl⟩
  have : sSup {m | ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} ≤
      Fintype.card V / 2 := by
    apply csSup_le hne
    rintro m ⟨M', hM', rfl⟩
    have := two_mul_ncard_le M' hM'; omega
  omega

/-- On the good event the realized loss is at most `2|I|`. -/
lemma matchLoss_le (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : S.card ≤ 2 * TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) +
      (isolatedSet G S).card + 1) :
    matchLoss G S ≤ 2 * ((isolatedSet G S).card : ℝ) := by
  unfold matchLoss
  have hK := two_mul_matchingNumber_le ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)))
  have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
  rw [hc] at hK
  have : TuranMatching.Clique.matchingNumber ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) ≤
      TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) + (isolatedSet G S).card := by
    omega
  have : (TuranMatching.Clique.matchingNumber
      ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) ≤
      TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) +
        ((isolatedSet G S).card : ℝ) := by exact_mod_cast this
  linarith

lemma matchLoss_le_card (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    matchLoss G S ≤ S.card := by
  unfold matchLoss
  have hK := two_mul_matchingNumber_le ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)))
  have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
  rw [hc] at hK
  have : (2 * TuranMatching.Clique.matchingNumber
      ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) ≤ S.card := by exact_mod_cast hK
  have : (0 : ℝ) ≤ TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) :=
    Nat.cast_nonneg _
  linarith

end RandRegSparse.T43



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

/-- `τ = ρ + K/n' + √(K/n')` with `ρ = (n − |S|)/n'`, `n' = n − 2K`. -/
noncomputable def tauP (n K s : ℕ) : ℝ :=
  ((n : ℝ) - s) / ((n : ℝ) - 2 * K) + K / ((n : ℝ) - 2 * K) + Real.sqrt (K / ((n : ℝ) - 2 * K))

section params
variable (S : Finset (Fin n)) (K : ℕ)

lemma tau_facts (hK : 1 ≤ K) (hn : 2 * K < n) :
    let n' : ℝ := (n : ℝ) - 2 * K
    let τ := tauP n K S.card
    0 < n' ∧ 0 < τ ∧ ∀ σ : ℝ, σ ≤ K / n' → ((n : ℝ) - S.card) / n' + σ ≤ τ ∧
      (((n : ℝ) - S.card) / n' + σ) * τ + K / n' ≤ τ ^ 2 := by
  intro n' τ
  have hn' : 0 < n' := by
    have : ((2 * K : ℕ) : ℝ) < n := by exact_mod_cast hn
    push_cast at this; simp only [n']; linarith
  have hSn : (S.card : ℝ) ≤ n := by
    have := card_le_univ S; simp at this; exact_mod_cast this
  have hρ : 0 ≤ ((n : ℝ) - S.card) / n' := div_nonneg (by linarith) hn'.le
  have hKn : 0 < (K : ℝ) / n' := div_pos (by exact_mod_cast hK) hn'
  set r := Real.sqrt ((K : ℝ) / n') with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hKn
  have hr2 : r ^ 2 = K / n' := Real.sq_sqrt hKn.le
  have hτ : τ = ((n : ℝ) - S.card) / n' + K / n' + r := rfl
  refine ⟨hn', by rw [hτ]; linarith, fun σ hσ => ⟨by rw [hτ]; linarith, ?_⟩⟩
  have h1 : (((n : ℝ) - S.card) / n' + σ) ≤ τ - r := by rw [hτ]; linarith
  have h2 : 0 ≤ τ := by rw [hτ]; linarith
  have h3 : r ≤ τ := by rw [hτ]; linarith
  calc (((n : ℝ) - S.card) / n' + σ) * τ + K / n'
      ≤ (τ - r) * τ + r * r := by rw [← sq, hr2]; nlinarith
    _ ≤ τ ^ 2 := by nlinarith

end params

/-! ### Isolated vertices -/

lemma iso_sub (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ isolatedSet (AFIsingKS.toGraph M) S) :
    M ∈ Ev ∅ (hx {v}) (hx Sᶜ) ∅ 0 0 := by
  simp only [isolatedSet, mem_filter] at hv
  simp only [Ev, mem_filter, mem_univ, true_and, PairCount.Ext, Finset.notMem_empty,
    zero_le, mul_zero, and_true, true_and, mem_hx, mem_singleton, mem_compl]
  refine ⟨fun q hq => by simp at hq, ?_⟩
  intro b hb
  by_cases h1 : (M.1 b).1 = v
  · exact Or.inl h1
  · right; left
    intro hS
    exact hv.2 _ hS ((toGraph_adj M _ _).2 ⟨fun h => h1 h.symm, b, hb, rfl⟩)

lemma iso_prob (M0 : Unit) (S : Finset (Fin n)) (K : ℕ) (hK : 1 ≤ K) (hn : 2 * K < n)
    (hd : 1 ≤ d) (v : Fin n) (hv : v ∈ S) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      v ∈ isolatedSet (AFIsingKS.toGraph M) S) ≤ tauP n K S.card ^ d := by
  obtain ⟨hn', hτ, hfac⟩ := tau_facts S K hK hn
  set n' : ℝ := (n : ℝ) - 2 * K
  set τ := tauP n K S.card
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set N' : ℝ := n' * d
  have hN' : 0 < N' := by positivity
  refine (cmProb_mono (fun M h => iso_sub M S v h)).trans ?_
  have hρ : 0 ≤ ((n : ℝ) - S.card) / n' := by
    have := card_le_univ S; simp at this
    exact div_nonneg (by have : (S.card : ℝ) ≤ n := by exact_mod_cast this
                         linarith) hn'.le
  have hσ : (0 : ℝ) ≤ K / n' := by positivity
  obtain ⟨-, hm0⟩ := hfac (K / n') le_rfl
  have hc : 1 ≤ (1 / (2 * N' * τ ^ 2)) * (2 * N' * τ ^ 2) := by
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  have h := cmProb_Ev_le (n := n) (d := d) (((n : ℝ) - S.card) / n') (K / n') τ
    (1 / (2 * N' * τ ^ 2)) N' hρ hσ hτ hN' (by positivity) hc (hx {v}) (hx Sᶜ) ∅ 0 0
    (by
      rw [card_hx, card_compl]; simp only [Fintype.card_fin]
      have : S.card ≤ n := by have := card_le_univ S; simpa using this
      push_cast [Nat.cast_sub this]
      simp only [N']; field_simp; rfl)
    (by simp; positivity)
    (by
      rw [card_hx]; simp only [card_singleton, one_mul]
      have : (d : ℝ) / N' ≤ K / n' := by
        simp only [N']; rw [div_le_div_iff₀ hN' hn']
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK
        nlinarith
      linarith)
    (disjoint_hx (by simpa using hv)) (by simp) (by simp)
    (by
      rw [card_hx]; simp only [card_singleton, one_mul, N', n']
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith)
  refine h.trans (le_of_eq ?_)
  rw [card_hx]; simp [F, a]


/-! ### Small components -/

lemma comp_sub (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) (h : CompE M S K) :
    ∃ k ∈ Icc 2 K, ∃ C ∈ S.powersetCard k, M ∈ Ev ∅ (hx C) (hx Sᶜ) ∅ 0 1 := by
  obtain ⟨C, hCS, h2, hK, hclo, x, hx1, hx2⟩ := h
  refine ⟨C.card, mem_Icc.2 ⟨h2, hK⟩, C, mem_powersetCard.2 ⟨hCS, rfl⟩, ?_⟩
  simp only [Ev, mem_filter, mem_univ, true_and]
  refine ⟨fun q hq => by simp at hq, ?_, Nat.zero_le _, ?_⟩
  · intro b hb
    rw [mem_hx] at hb
    rcases hclo b hb with h | h
    · exact Or.inl (mem_hx.2 h)
    · exact Or.inr (Or.inl (mem_hx.2 (by simpa using h)))
  · have hsub : ({x, M.1 x} : Finset (Fin n × Fin d)) ⊆ (hx C).filter (fun b => M.1 b ∈ hx C) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.2 ⟨mem_hx.2 hx1, mem_hx.2 hx2⟩
      · refine mem_filter.2 ⟨mem_hx.2 hx2, ?_⟩
        rw [Pairing.partner_partner]; exact mem_hx.2 hx1
    have := card_le_card hsub
    rw [card_pair (Pairing.partner_ne M x).symm] at this
    omega

lemma comp_prob (S : Finset (Fin n)) (K : ℕ) (hK : 1 ≤ K) (hn : 2 * K < n) (hd : 1 ≤ d) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => CompE M S K) ≤
      ∑ k ∈ Icc 2 K, (S.card.choose k : ℝ) * (tauP n K S.card ^ (k * d) *
        ((1 / (2 * (((n : ℝ) - 2 * K) * d) * tauP n K S.card ^ 2)) * ((k * d : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨hn', hτ, hfac⟩ := tau_facts S K hK hn
  set n' : ℝ := (n : ℝ) - 2 * K
  set τ := tauP n K S.card
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set N' : ℝ := n' * d
  have hN' : 0 < N' := by positivity
  refine (cmProb_mono (fun M h => comp_sub M S K h)).trans ?_
  refine (cmProb_exists_le _ _).trans (sum_le_sum fun k hk => ?_)
  rw [mem_Icc] at hk
  refine (cmProb_exists_le _ _).trans ?_
  rw [← card_powersetCard k S, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro C hC
  rw [mem_powersetCard] at hC
  have hρ : 0 ≤ ((n : ℝ) - S.card) / n' := by
    have := card_le_univ S; simp at this
    exact div_nonneg (by have : (S.card : ℝ) ≤ n := by exact_mod_cast this
                         linarith) hn'.le
  have hσ : (0 : ℝ) ≤ K / n' := by positivity
  obtain ⟨-, hm0⟩ := hfac (K / n') le_rfl
  have hc : 1 ≤ (1 / (2 * N' * τ ^ 2)) * (2 * N' * τ ^ 2) := by
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk.2
  have h := cmProb_Ev_le (n := n) (d := d) (((n : ℝ) - S.card) / n') (K / n') τ
    (1 / (2 * N' * τ ^ 2)) N' hρ hσ hτ hN' (by positivity) hc (hx C) (hx Sᶜ) ∅ 0 1
    (by
      rw [card_hx, card_compl]; simp only [Fintype.card_fin]
      have : S.card ≤ n := by have := card_le_univ S; simpa using this
      push_cast [Nat.cast_sub this]
      simp only [N']; field_simp; rfl)
    (by simp; positivity)
    (by
      rw [card_hx, hC.2]
      have : ((k * d : ℕ) : ℝ) / N' ≤ K / n' := by
        simp only [N']; rw [div_le_div_iff₀ hN' hn']; push_cast
        have : 0 ≤ (d : ℝ) * n' := by positivity
        nlinarith
      push_cast at this ⊢; linarith)
    (disjoint_hx (disjoint_left.2 fun v hv hv' => (mem_compl.1 hv) (hC.1 hv'))) (by simp) (by simp)
    (by
      rw [card_hx, hC.2]; simp only [N', n']; push_cast
      have : 0 ≤ (d : ℝ) := by positivity
      nlinarith)
  refine h.trans (le_of_eq ?_)
  rw [card_hx, hC.2]; simp [F, a]

/-! ### Congestion -/

lemma cong_sub (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) (h : CongE M S K) :
    ∃ t ∈ Icc 1 K, ∃ s ∈ range t, ∃ T ∈ S.powersetCard t, ∃ U ∈ S.powersetCard s,
      Disjoint U T ∧ M ∈ Ev ∅ (hx T) (hx Sᶜ) (hx U) (s + 1) 0 := by
  obtain ⟨U, T, hUS, hTS, hUT, h1, h2, heq, hge⟩ := h
  refine ⟨T.card, mem_Icc.2 ⟨by omega, h2⟩, U.card, mem_range.2 (by omega), T,
    mem_powersetCard.2 ⟨hTS, rfl⟩, U, mem_powersetCard.2 ⟨hUS, rfl⟩, hUT, ?_⟩
  simp only [Ev, mem_filter, mem_univ, true_and]
  refine ⟨fun q hq => by simp at hq, ?_, ?_, Nat.zero_le _⟩
  · intro b hb
    rw [mem_hx] at hb
    by_contra hcon
    simp only [mem_hx, mem_compl, not_or, not_not] at hcon
    obtain ⟨hwT, hwS, hwU⟩ := hcon
    have hlt : cmEdgeCount M U T < cmEdgeCount M (S \ T) T := by
      unfold cmEdgeCount
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨M.1 b, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, mem_sdiff, Pairing.partner_partner]
          exact ⟨⟨hwS, hwT⟩, hb⟩
        · simp only [mem_filter, mem_univ, true_and, not_and]
          intro h; exact absurd h hwU
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, mem_sdiff] at hx ⊢
        exact ⟨⟨hUS hx.1, fun h => disjoint_left.1 hUT hx.1 h⟩, hx.2⟩
    omega
  · refine le_trans hge ?_
    unfold cmEdgeCount
    apply card_le_card_of_injOn (fun x => M.1 x)
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, Set.mem_ofPred_eq, mem_hx, Pairing.partner_partner]
      exact ⟨hx.2, hx.1⟩
    · intro x _ y _ hxy; exact M.1.injective hxy

lemma cong_prob (S : Finset (Fin n)) (K : ℕ) (hK : 1 ≤ K) (hn : 2 * K < n) (hd : 1 ≤ d) :
    AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => CongE M S K) ≤
      ∑ t ∈ Icc 1 K, ∑ s ∈ range t, (S.card.choose t : ℝ) * ((S.card.choose s : ℝ) *
        (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / tauP n K S.card) ^ (s + 1) *
          tauP n K S.card ^ (t * d))) := by
  obtain ⟨hn', hτ, hfac⟩ := tau_facts S K hK hn
  set n' : ℝ := (n : ℝ) - 2 * K
  set τ := tauP n K S.card
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set N' : ℝ := n' * d
  have hN' : 0 < N' := by positivity
  refine (cmProb_mono (fun M h => cong_sub M S K h)).trans ?_
  refine (cmProb_exists_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [mem_Icc] at ht
  refine (cmProb_exists_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [mem_range] at hs
  refine (cmProb_exists_le _ _).trans ?_
  rw [← card_powersetCard t S, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro T hT
  rw [mem_powersetCard] at hT
  refine (cmProb_exists_le _ _).trans ?_
  rw [← card_powersetCard s S, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro U hU
  rw [mem_powersetCard] at hU
  have hbound0 : 0 ≤ (((t * d).choose (s + 1) : ℝ) * ((s / n') / τ) ^ (s + 1) * τ ^ (t * d)) := by
    have : 0 ≤ (s : ℝ) / n' := div_nonneg (Nat.cast_nonneg _) hn'.le
    positivity
  by_cases hUT : Disjoint U T
  swap
  · refine le_trans (le_of_eq ?_) hbound0
    unfold AFIsingKS.cmProb; simp [hUT]
  have hρ : 0 ≤ ((n : ℝ) - S.card) / n' := by
    have := card_le_univ S; simp at this
    exact div_nonneg (by have : (S.card : ℝ) ≤ n := by exact_mod_cast this
                         linarith) hn'.le
  have hsK : (s : ℝ) ≤ K := by exact_mod_cast (by omega : s ≤ K)
  have hσ : (0 : ℝ) ≤ s / n' := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hσK : (s : ℝ) / n' ≤ K / n' := div_le_div_of_nonneg_right hsK hn'.le
  obtain ⟨-, hm0⟩ := hfac (s / n') hσK
  have hc : 1 ≤ (1 / (2 * N' * τ ^ 2)) * (2 * N' * τ ^ 2) := by
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  have htK : (t : ℝ) ≤ K := by exact_mod_cast ht.2
  have h := cmProb_Ev_le (n := n) (d := d) (((n : ℝ) - S.card) / n') (s / n') τ
    (1 / (2 * N' * τ ^ 2)) N' hρ hσ hτ hN' (by positivity) hc (hx T) (hx Sᶜ) (hx U) (s + 1) 0
    (by
      rw [card_hx, card_compl]; simp only [Fintype.card_fin]
      have : S.card ≤ n := by have := card_le_univ S; simpa using this
      push_cast [Nat.cast_sub this]
      simp only [N']; field_simp; rfl)
    (by rw [card_hx, hU.2]; simp only [N']; push_cast; field_simp; rfl)
    (by
      rw [card_hx, hT.2]
      have : ((t * d : ℕ) : ℝ) / N' ≤ K / n' := by
        simp only [N']; rw [div_le_div_iff₀ hN' hn']; push_cast
        have : 0 ≤ (d : ℝ) * n' := by positivity
        nlinarith
      push_cast at this ⊢; linarith)
    (disjoint_hx (disjoint_left.2 fun v hv hv' => (mem_compl.1 hv) (hT.1 hv')))
    (disjoint_hx hUT)
    (disjoint_hx (disjoint_left.2 fun v hv hv' => (mem_compl.1 hv) (hU.1 hv')))
    (by
      rw [card_hx, hT.2]; simp only [N', n']; push_cast
      have : 0 ≤ (d : ℝ) := by positivity
      nlinarith)
  refine (cmProb_mono (fun M h => h.2)).trans (h.trans (le_of_eq ?_))
  rw [card_hx, hT.2]; simp [F, a]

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



namespace RandRegSparse.R43

open Finset Real

lemma k_sq_le (k : ℕ) : k ^ 2 ≤ 2 * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp [Nat.factorial]
    · rw [Nat.factorial_succ]
      have h1 : k + 1 ≤ 2 * k.factorial := by
        have := Nat.self_le_factorial k; omega
      calc (k + 1) ^ 2 = (k + 1) * (k + 1) := by ring
        _ ≤ (k + 1) * (2 * k.factorial) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((k + 1) * k.factorial) := by ring

lemma factorial_le_mul_pow {a b : ℕ} (h : a ≤ b) : b.factorial ≤ a.factorial * b ^ (b - a) := by
  have h1 := Nat.factorial_mul_descFactorial (Nat.sub_le b a)
  rw [Nat.sub_sub_self h] at h1
  rw [← h1]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow b _)

lemma pow_le_exp_mul_factorial (t : ℕ) : (t : ℝ) ^ t ≤ exp t * t.factorial := by
  have := Real.pow_div_factorial_le_exp (x := (t : ℝ)) (Nat.cast_nonneg t) t
  rwa [div_le_iff₀ (by positivity)] at this

lemma geom_Icc_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (a K : ℕ) :
    ∑ k ∈ Icc a K, x ^ k ≤ 2 * x ^ a := by
  have h := geom_sum_Ico_le_of_lt_one (m := a) (n := K + 1) hx0 (by linarith)
  have hI : Icc a K = Ico a (K + 1) := by ext k; simp [Nat.lt_succ_iff]
  rw [hI]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ x ^ a := pow_nonneg hx0 a
  nlinarith

/-- Bound on the small-component sum. -/
lemma R_comp (n K d sc : ℕ) (τ : ℝ) (hsc : sc ≤ n) (hK4 : 4 * K ≤ n) (hd : 1 ≤ d)
    (hτ : 0 < τ) (hn : 1 ≤ n) (hx : (n : ℝ) * τ ^ d ≤ 1 / 2) :
    ∑ k ∈ Icc 2 K, (sc.choose k : ℝ) * (τ ^ (k * d) *
        ((1 / (2 * (((n : ℝ) - 2 * K) * d) * τ ^ 2)) * ((k * d : ℕ) : ℝ) ^ 2)) ≤
      4 * d * n * τ ^ (2 * d) / τ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnK : (n : ℝ) ≤ 2 * ((n : ℝ) - 2 * K) := by
    have : ((4 * K : ℕ) : ℝ) ≤ n := by exact_mod_cast hK4
    push_cast at this; linarith
  set x := (n : ℝ) * τ ^ d
  have hx0 : 0 ≤ x := by positivity
  have hterm : ∀ k ∈ Icc 2 K, (sc.choose k : ℝ) * (τ ^ (k * d) *
      ((1 / (2 * (((n : ℝ) - 2 * K) * d) * τ ^ 2)) * ((k * d : ℕ) : ℝ) ^ 2)) ≤
      (2 * d / (n * τ ^ 2)) * x ^ k := by
    intro k _
    have hC : (sc.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := by
      refine le_trans ?_ (Nat.choose_le_pow_div k n)
      exact_mod_cast Nat.choose_le_choose k hsc
    have hk2 : ((k : ℝ)) ^ 2 ≤ 2 * k.factorial := by exact_mod_cast k_sq_le k
    have hf : (0 : ℝ) < k.factorial := by positivity
    have hden : 0 < 2 * (((n : ℝ) - 2 * K) * d) * τ ^ 2 := by
      have : 0 < (n : ℝ) - 2 * K := by linarith
      positivity
    have h1 : (1 / (2 * (((n : ℝ) - 2 * K) * d) * τ ^ 2)) * ((k * d : ℕ) : ℝ) ^ 2 ≤
        (k : ℝ) ^ 2 * d / (n * τ ^ 2) := by
      push_cast
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by positivity)]
      have : 0 ≤ (k : ℝ) ^ 2 * d ^ 2 * τ ^ 2 := by positivity
      nlinarith
    calc (sc.choose k : ℝ) * (τ ^ (k * d) *
          ((1 / (2 * (((n : ℝ) - 2 * K) * d) * τ ^ 2)) * ((k * d : ℕ) : ℝ) ^ 2))
        ≤ ((n : ℝ) ^ k / k.factorial) * (τ ^ (k * d) * ((k : ℝ) ^ 2 * d / (n * τ ^ 2))) := by
          gcongr
      _ = ((k : ℝ) ^ 2 / k.factorial) * (d / (n * τ ^ 2)) * ((n : ℝ) * τ ^ d) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm d k]; field_simp
      _ ≤ 2 * (d / (n * τ ^ 2)) * x ^ k := by
          gcongr
          rw [div_le_iff₀ hf]; exact hk2
      _ = (2 * d / (n * τ ^ 2)) * x ^ k := by ring
  calc _ ≤ ∑ k ∈ Icc 2 K, (2 * d / (n * τ ^ 2)) * x ^ k := sum_le_sum hterm
    _ = (2 * d / (n * τ ^ 2)) * ∑ k ∈ Icc 2 K, x ^ k := by rw [mul_sum]
    _ ≤ (2 * d / (n * τ ^ 2)) * (2 * x ^ 2) := by
        gcongr; exact geom_Icc_le hx0 hx 2 K
    _ = 4 * d * n * τ ^ (2 * d) / τ ^ 2 := by
        simp only [x]; rw [mul_pow, ← pow_mul]; field_simp; ring_nf


/-- `z^{s+1}/(s!(s+1)!) ≤ z^t/((t−1)! t!)` for `s < t` and `z ≥ t²`. -/
lemma shift_le (s t : ℕ) (hst : s < t) (z : ℝ) (hz : (t : ℝ) ^ 2 ≤ z) :
    z ^ (s + 1) / (s.factorial * (s + 1).factorial) ≤
      z ^ t / ((t - 1).factorial * t.factorial) := by
  have ht : 1 ≤ t := by omega
  have h1 := factorial_le_mul_pow (Nat.le_sub_one_of_lt hst : s ≤ t - 1)
  have h2 := factorial_le_mul_pow (hst : s + 1 ≤ t)
  have e1 : t - 1 - s = t - (s + 1) := by omega
  rw [e1] at h1
  set j := t - (s + 1) with hj
  have hzt : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have h1' : ((t - 1).factorial : ℝ) ≤ s.factorial * (t : ℝ) ^ j := by
    have : ((t - 1).factorial : ℝ) ≤ s.factorial * ((t - 1 : ℕ) : ℝ) ^ j := by exact_mod_cast h1
    refine this.trans ?_
    gcongr; exact_mod_cast Nat.sub_le t 1
  have h2' : (t.factorial : ℝ) ≤ (s + 1).factorial * (t : ℝ) ^ j := by exact_mod_cast h2
  have hzj : ((t : ℝ) ^ 2) ^ j ≤ z ^ j := pow_le_pow_left₀ (by positivity) hz j
  have hpow : z ^ t = z ^ (s + 1) * z ^ j := by rw [← pow_add]; congr 1; omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), hpow]
  calc z ^ (s + 1) * ((t - 1).factorial * t.factorial)
      ≤ z ^ (s + 1) * ((s.factorial * (t : ℝ) ^ j) * ((s + 1).factorial * (t : ℝ) ^ j)) := by
        gcongr
    _ = z ^ (s + 1) * ((t : ℝ) ^ 2) ^ j * (s.factorial * (s + 1).factorial) := by ring
    _ ≤ z ^ (s + 1) * z ^ j * (s.factorial * (s + 1).factorial) := by gcongr

/-- Bound on the congestion sum. -/
lemma R_cong (n K d sc : ℕ) (τ : ℝ) (hsc : sc ≤ n) (hK4 : 4 * K ≤ n) (hd : 1 ≤ d)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hn : 1 ≤ n)
    (hy : 2 * exp 2 * d * n * τ ^ (d - 1) ≤ 1 / 4) :
    ∑ t ∈ Icc 1 K, ∑ s ∈ range t, (sc.choose t : ℝ) * ((sc.choose s : ℝ) *
        (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1) *
          τ ^ (t * d))) ≤ 8 * exp 2 * d * τ ^ (d - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnK : (n : ℝ) ≤ 2 * ((n : ℝ) - 2 * K) := by
    have : ((4 * K : ℕ) : ℝ) ≤ n := by exact_mod_cast hK4
    push_cast at this; linarith
  have hn2 : 0 < (n : ℝ) - 2 * K := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = 2 * exp 2 * d * n * τ ^ (d - 1) := ⟨_, rfl⟩
  rw [← hydef] at hy
  have hy0 : 0 ≤ y := by rw [hydef]; positivity
  have hτd : τ ^ d = τ * τ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- inner bound
  have hinner : ∀ t ∈ Icc 1 K, ∀ s ∈ range t, (sc.choose s : ℝ) *
      (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1)) ≤
      (1 / n) * ((2 * t ^ 2 * d / τ) ^ t / ((t - 1).factorial * t.factorial)) := by
    intro t ht s hs
    rw [mem_range] at hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp only [Nat.cast_zero, zero_div, ne_eq, add_eq_zero, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero]
      positivity
    have hC1 : (sc.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := by
      refine le_trans ?_ (Nat.choose_le_pow_div s n)
      exact_mod_cast Nat.choose_le_choose s hsc
    have hC2 : ((t * d).choose (s + 1) : ℝ) ≤ ((t * d : ℕ) : ℝ) ^ (s + 1) / (s + 1).factorial :=
      Nat.choose_le_pow_div (s + 1) (t * d)
    have hst : (s : ℝ) ≤ t := by exact_mod_cast hs.le
    have h3 : (s / ((n : ℝ) - 2 * K)) / τ ≤ 2 * t / (n * τ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (t : ℝ) * τ := by positivity
      have : (s : ℝ) * (n * τ) ≤ t * (n * τ) := by gcongr
      nlinarith
    have h4 : 0 ≤ (s / ((n : ℝ) - 2 * K)) / τ := by positivity
    have hz : ((t : ℝ)) ^ 2 ≤ 2 * t ^ 2 * d / τ := by
      rw [le_div_iff₀ hτ]
      have : 0 ≤ (t : ℝ) ^ 2 := by positivity
      nlinarith
    calc (sc.choose s : ℝ) * (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1))
        ≤ ((n : ℝ) ^ s / s.factorial) * ((((t * d : ℕ) : ℝ) ^ (s + 1) / (s + 1).factorial) *
            (2 * t / (n * τ)) ^ (s + 1)) := by gcongr
      _ = (1 / n) * ((2 * t ^ 2 * d / τ) ^ (s + 1) / (s.factorial * (s + 1).factorial)) := by
          push_cast
          rw [div_pow, div_pow, mul_pow (n : ℝ) τ, pow_succ (n : ℝ) s]
          field_simp; ring
      _ ≤ (1 / n) * ((2 * t ^ 2 * d / τ) ^ t / ((t - 1).factorial * t.factorial)) := by
          exact mul_le_mul_of_nonneg_left (shift_le s t hs _ hz) (by positivity)
  -- per-t bound
  have hper : ∀ t ∈ Icc 1 K, ∑ s ∈ range t, (sc.choose t : ℝ) * ((sc.choose s : ℝ) *
      (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1) * τ ^ (t * d))) ≤
      (1 / n) * (2 * y) ^ t := by
    intro t ht
    have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
    have hCt : (sc.choose t : ℝ) ≤ (n : ℝ) ^ t / t.factorial := by
      refine le_trans ?_ (Nat.choose_le_pow_div t n)
      exact_mod_cast Nat.choose_le_choose t hsc
    have hfac : ((t : ℝ)) ^ t ≤ exp t * t.factorial := pow_le_exp_mul_factorial t
    have hf1 : (1 : ℝ) ≤ (t - 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    have htf : (0 : ℝ) < t.factorial := by positivity
    have ht2 : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc ∑ s ∈ range t, (sc.choose t : ℝ) * ((sc.choose s : ℝ) *
          (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1) * τ ^ (t * d)))
        = ∑ s ∈ range t, ((sc.choose t : ℝ) * τ ^ (t * d)) * ((sc.choose s : ℝ) *
          (((t * d).choose (s + 1) : ℝ) * ((s / ((n : ℝ) - 2 * K)) / τ) ^ (s + 1))) := by
          apply sum_congr rfl; intro s _; ring
      _ ≤ ∑ s ∈ range t, ((sc.choose t : ℝ) * τ ^ (t * d)) *
          ((1 / n) * ((2 * t ^ 2 * d / τ) ^ t / ((t - 1).factorial * t.factorial))) := by
          apply sum_le_sum; intro s hs
          exact mul_le_mul_of_nonneg_left (hinner t ht s hs) (by positivity)
      _ = t * (((sc.choose t : ℝ) * τ ^ (t * d)) *
          ((1 / n) * ((2 * t ^ 2 * d / τ) ^ t / ((t - 1).factorial * t.factorial)))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ t * ((((n : ℝ) ^ t / t.factorial) * τ ^ (t * d)) *
          ((1 / n) * ((2 * t ^ 2 * d / τ) ^ t / ((t - 1).factorial * t.factorial)))) := by
          gcongr
      _ = (t / n) * (((t : ℝ) ^ t) ^ 2 / (t.factorial ^ 2 * (t - 1).factorial)) *
          (2 * d * n * τ ^ (d - 1)) ^ t := by
          have e1 : τ ^ (t * d) = τ ^ t * (τ ^ (d - 1)) ^ t := by
            rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hd, ← pow_mul, mul_comm]
          have e2 : (2 * (t : ℝ) ^ 2 * d / τ) ^ t = 2 ^ t * ((t : ℝ) ^ t) ^ 2 * (d : ℝ) ^ t / τ ^ t := by
            rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
          rw [e1, e2, mul_pow, mul_pow, mul_pow]
          have : (0 : ℝ) < τ ^ t := by positivity
          field_simp
      _ ≤ (t / n) * (exp 2 ^ t) * (2 * d * n * τ ^ (d - 1)) ^ t := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          have h5 : ((t : ℝ) ^ t) ^ 2 ≤ (exp t * t.factorial) ^ 2 := by gcongr
          have h6 : exp (2 : ℝ) ^ t = exp t ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
          rw [h6]
          calc ((t : ℝ) ^ t) ^ 2 ≤ (exp t * t.factorial) ^ 2 := h5
            _ = exp t ^ 2 * (t.factorial ^ 2 * 1) := by ring
            _ ≤ exp t ^ 2 * (t.factorial ^ 2 * (t - 1).factorial) := by gcongr
      _ = (t / n) * y ^ t := by
          rw [hydef, show (2 * exp 2 * d * n * τ ^ (d - 1)) = exp 2 * (2 * d * n * τ ^ (d - 1)) by ring,
            mul_pow]; ring
      _ ≤ (2 ^ t / n) * y ^ t := by gcongr
      _ = (1 / n) * (2 * y) ^ t := by rw [mul_pow]; ring
  calc _ ≤ ∑ t ∈ Icc 1 K, (1 / n) * (2 * y) ^ t := sum_le_sum hper
    _ = (1 / n) * ∑ t ∈ Icc 1 K, (2 * y) ^ t := by rw [mul_sum]
    _ ≤ (1 / n) * (2 * (2 * y) ^ 1) := by
        gcongr; exact geom_Icc_le (by positivity) (by linarith) 1 K
    _ = 8 * exp 2 * d * τ ^ (d - 1) := by rw [hydef]; field_simp; ring

end RandRegSparse.R43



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



namespace RandRegSparse.R43

open Finset Real

lemma sw_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ SparseMatchingDesign.survivalWeight n p S := by
  unfold SparseMatchingDesign.survivalWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma sw_mgf (n : ℕ) (p x : ℝ) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S * x ^ S.card =
      (p * x + (1 - p)) ^ n := by
  unfold SparseMatchingDesign.survivalWeight
  have h := Finset.sum_pow_mul_eq_add_pow (p * x) (1 - p) (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [← h]
  refine sum_congr rfl fun S _ => ?_
  rw [card_compl, Fintype.card_fin, mul_pow]; ring

lemma sw_sum (n : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S = 1 := by
  have := sw_mgf n p 1
  simp only [one_pow, mul_one] at this
  rw [this]; simp

/-- Lower-tail Chernoff bound for the size of the surviving set. -/
lemma chernoff (n : ℕ) (p η : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) < (1 - η) * p * n),
      SparseMatchingDesign.survivalWeight n p S ≤ exp (-(p * n * η ^ 2 / 4)) := by
  set lam := η / 2 with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam ≤ 1 / 2 := by linarith
  set a := (1 - η) * p * n
  -- Markov with the exponential moment
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) < a),
      SparseMatchingDesign.survivalWeight n p S ≤
      ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (exp (lam * a) * exp (-lam) ^ S.card) := by
    rw [sum_filter]
    refine sum_le_sum fun S _ => ?_
    have hw := sw_nonneg n p hp0.le hp1 S
    split_ifs with h
    · rw [← exp_nat_mul, ← exp_add]
      have : 1 ≤ exp (lam * a + S.card * -lam) := one_le_exp (by nlinarith)
      nlinarith
    · positivity
  have h2 : ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (exp (lam * a) * exp (-lam) ^ S.card) =
      exp (lam * a) * (p * exp (-lam) + (1 - p)) ^ n := by
    rw [← sw_mgf, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring
  -- bound the MGF
  have h3 : p * exp (-lam) + (1 - p) ≤ exp (-(p * (lam - lam ^ 2))) := by
    have hb := abs_exp_sub_one_sub_id_le (x := -lam) (by rw [abs_neg, abs_of_pos hl0]; linarith)
    have hb' : exp (-lam) ≤ 1 - lam + lam ^ 2 := by
      have := (abs_le.1 hb).2; nlinarith
    have := add_one_le_exp (-(p * (lam - lam ^ 2)))
    nlinarith
  have h4 : (p * exp (-lam) + (1 - p)) ^ n ≤ exp (-(p * (lam - lam ^ 2))) ^ n :=
    pow_le_pow_left₀ (by have := exp_pos (-lam); nlinarith) h3 n
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (lam * a) * exp (-(p * (lam - lam ^ 2))) ^ n :=
        mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    _ = exp (lam * a - n * (p * (lam - lam ^ 2))) := by
        rw [← exp_nat_mul, ← exp_add]; ring_nf
    _ = exp (-(p * n * η ^ 2 / 4)) := by
        congr 1; rw [hlam]; simp only [a]; ring

end RandRegSparse.R43



namespace RandRegSparse.R43

open Real Filter Asymptotics

lemma ev_log_le (r c : ℝ) (hr : 0 < r) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, log x ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hc, eventually_ge_atTop 1] with x h1 h2
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg h2),
    abs_of_nonneg (by positivity)] at h1

lemma ev_log_ge (c : ℝ) : ∀ᶠ x : ℝ in atTop, c ≤ log x :=
  tendsto_log_atTop.eventually_ge_atTop c

/-- `A * log x * x^(-a) ≤ x^(-b)` eventually when `b < a`. -/
lemma ev_log_rpow (A a b : ℝ) (hA : 0 < A) (hab : b < a) :
    ∀ᶠ x : ℝ in atTop, A * log x * x ^ (-a) ≤ x ^ (-b) := by
  filter_upwards [ev_log_le (a - b) (1 / A) (by linarith) (by positivity),
    eventually_gt_atTop 0] with x h1 h2
  have hxa : 0 < x ^ (-a) := rpow_pos_of_pos h2 _
  calc A * log x * x ^ (-a) ≤ A * (1 / A * x ^ (a - b)) * x ^ (-a) := by gcongr
    _ = x ^ (a - b) * x ^ (-a) := by field_simp
    _ = x ^ (-b) := by rw [← rpow_add h2]; ring_nf

lemma asym (δ ℓ b Q κ c : ℝ) (hδ : 0 < δ) (hℓ : 0 < ℓ) (hb : 0 < b) (hQ : 0 < Q) (hκ : 0 < κ)
    (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ (1 + δ) * log x / ℓ ∧ 1 / b ≤ (1 + δ) * log x / ℓ ∧
      exp 2 ≤ (1 + δ) * log x / ℓ ∧ (1 + δ) * log x / ℓ ≤ x ∧
      8 * log ((1 + δ) * log x / ℓ) / ((1 + δ) * log x / ℓ) + 3 / x ≤ κ ∧
      x ^ (-δ / 2) ≤ 1 / 2 ∧
      2 * exp 2 * ((1 + δ) * log x / ℓ) * x ^ (-δ / 2) / Q ≤ 1 / 4 ∧
      8 * exp 2 / Q * ((1 + δ) * log x / ℓ) * x ^ (-δ / 2) ≤ x ^ (-δ / 8) ∧
      4 / Q ^ 2 * ((1 + δ) * log x / ℓ) * x ^ (-δ) ≤ x ^ (-δ / 8) ∧
      x * exp (-(16 * log x ^ 2)) ≤ x ^ (-δ / 8) ∧
      3 * x * exp (-(c * x)) ≤ x ^ (-δ / 8) := by
  have hc1 : 0 < (1 + δ) / ℓ := by positivity
  -- d₀ → ∞
  have hd0 : Tendsto (fun x : ℝ => (1 + δ) * log x / ℓ) atTop atTop := by
    have := tendsto_log_atTop.const_mul_atTop hc1
    refine this.congr fun x => ?_; ring
  have hlogy : ∀ᶠ y : ℝ in atTop, 8 * log y / y ≤ κ / 2 := by
    filter_upwards [ev_log_le 1 (κ / 16) one_pos (by positivity), eventually_gt_atTop 0]
      with y h1 h2
    rw [rpow_one] at h1
    rw [div_le_iff₀ h2]; linarith
  have hx4 : ∀ᶠ x : ℝ in atTop, x ^ (-δ / 2) ≤ 1 / 2 := by
    have := (tendsto_rpow_neg_atTop (y := δ / 2) (by positivity)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [this] with x hx
    rw [show -δ / 2 = -(δ / 2) by ring]; exact hx.le
  have hx5 : ∀ᶠ x : ℝ in atTop, 2 * exp 2 * ((1 + δ) * log x / ℓ) * x ^ (-δ / 2) / Q ≤ 1 / 4 := by
    have := ev_log_rpow (2 * exp 2 * ((1 + δ) / ℓ) / Q * 4) (δ / 2) 0 (by positivity)
      (by positivity)
    filter_upwards [this] with x hx
    rw [neg_zero, rpow_zero] at hx
    have e : 2 * exp 2 * ((1 + δ) * log x / ℓ) * x ^ (-δ / 2) / Q =
        (2 * exp 2 * ((1 + δ) / ℓ) / Q * 4 * log x * x ^ (-(δ / 2))) / 4 := by ring_nf
    rw [e]; linarith
  have hx6 : ∀ᶠ x : ℝ in atTop,
      8 * exp 2 / Q * ((1 + δ) * log x / ℓ) * x ^ (-δ / 2) ≤ x ^ (-δ / 8) := by
    have := ev_log_rpow (8 * exp 2 / Q * ((1 + δ) / ℓ)) (δ / 2) (δ / 8) (by positivity)
      (by linarith)
    filter_upwards [this] with x hx
    convert hx using 2 <;> ring_nf
  have hx7 : ∀ᶠ x : ℝ in atTop,
      4 / Q ^ 2 * ((1 + δ) * log x / ℓ) * x ^ (-δ) ≤ x ^ (-δ / 8) := by
    have := ev_log_rpow (4 / Q ^ 2 * ((1 + δ) / ℓ)) δ (δ / 8) (by positivity) (by linarith)
    filter_upwards [this] with x hx
    convert hx using 2 <;> ring_nf
  have hx8 : ∀ᶠ x : ℝ in atTop, x * exp (-(16 * log x ^ 2)) ≤ x ^ (-δ / 8) := by
    filter_upwards [ev_log_ge ((1 + δ / 8) / 16), eventually_gt_atTop 0] with x hL hx
    rw [rpow_def_of_pos hx]
    rw [show x * exp (-(16 * log x ^ 2)) = exp (log x + -(16 * log x ^ 2)) by
      rw [exp_add, exp_log hx], exp_le_exp]
    have : 0 ≤ log x := le_trans (by positivity) hL
    nlinarith
  have hx9 : ∀ᶠ x : ℝ in atTop, 3 * x * exp (-(c * x)) ≤ x ^ (-δ / 8) := by
    filter_upwards [ev_log_le 1 (c / (2 * (1 + δ / 8))) one_pos (by positivity),
      eventually_ge_atTop (2 * log 3 / c), eventually_ge_atTop 1] with x hL hx3 hx
    rw [rpow_one] at hL
    have hx0 : 0 < x := by linarith
    rw [rpow_def_of_pos hx0]
    rw [show 3 * x * exp (-(c * x)) = exp (log 3 + log x + -(c * x)) by
      rw [exp_add, exp_add, exp_log hx0, exp_log (by norm_num)], exp_le_exp]
    have hlx : 0 ≤ log x := log_nonneg hx
    have h1 : (1 + δ / 8) * log x ≤ c * x / 2 := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1 + δ / 8 by positivity)
      have e : (1 + δ / 8) * (c / (2 * (1 + δ / 8)) * x) = c * x / 2 := by field_simp
      linarith
    have h2 : log 3 ≤ c * x / 2 := by
      rw [div_le_iff₀ hc] at hx3; linarith
    nlinarith
  filter_upwards [eventually_ge_atTop 1, hd0.eventually_ge_atTop 1,
    hd0.eventually_ge_atTop (1 / b), hd0.eventually_ge_atTop (exp 2),
    ev_log_le 1 (ℓ / (1 + δ)) one_pos (by positivity), hd0.eventually hlogy,
    eventually_ge_atTop (6 / κ), hx4, hx5, hx6, hx7, hx8, hx9]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine ⟨h1, h2, h3, h4, ?_, ?_, h8, h9, h10, h11, h12, h13⟩
  · rw [rpow_one] at h5
    rw [div_le_iff₀ hℓ]
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + δ by positivity)
    have e : (1 + δ) * (ℓ / (1 + δ) * x) = x * ℓ := by field_simp
    linarith
  · have hx0 : 0 < x := by linarith
    have : 3 / x ≤ κ / 2 := by
      rw [div_le_iff₀ hx0]; rw [div_le_iff₀ hκ] at h7; linarith
    linarith

end RandRegSparse.R43



namespace RandRegSparse.T43

open Finset Real RandRegSparse.R43
open scoped Classical

variable {n d : ℕ}

lemma matching_nonempty (h : Even (n * d)) : Nonempty (AFIsingKS.Matching n d) := by
  obtain ⟨m, hm⟩ := h
  let e : Fin n × Fin d ≃ Fin m × Fin 2 :=
    finProdFinEquiv.trans ((finCongr (by omega : n * d = m * 2)).trans finProdFinEquiv.symm)
  let f : Equiv.Perm (Fin m × Fin 2) := Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1)
  let g : Equiv.Perm (Fin n × Fin d) := e.trans (f.trans e.symm)
  have key : ∀ b : Fin 2, Equiv.swap (0 : Fin 2) 1 b ≠ b := by decide
  have key2 : ∀ b : Fin 2, Equiv.swap (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1 b) = b := by decide
  have hf : ∀ y, f (f y) = y := by
    rintro ⟨i, b⟩
    simp only [f, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, key2]
  refine ⟨⟨g, ?_, ?_⟩⟩
  · intro x
    simp only [g, Equiv.trans_apply, Equiv.apply_symm_apply, hf, Equiv.symm_apply_apply]
  · intro x hx
    have h1 : f (e x) = e x := by
      have := congrArg e hx
      simpa [g] using this
    simp only [f, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Prod.ext_iff,
      true_and] at h1
    exact key _ h1.2

lemma card_matching_pos (h : Even (n * d)) : 0 < Fintype.card (AFIsingKS.Matching n d) :=
  Fintype.card_pos_iff.2 (matching_nonempty h)

/-- The bad event for the surviving set `S`. -/
def Bad (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  S.card < 5 * K ∨ CutE M K ∨ CongE M S K ∨ CompE M S K

/-- Pointwise upper bound for the loss on `S`. -/
noncomputable def YS (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : ℝ :=
  2 * ((isolatedSet (AFIsingKS.toGraph M) S).card : ℝ) + S.card * (if Bad M S K then 1 else 0)

lemma matchLoss_le_YS (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) (hK : 2 ≤ K) :
    matchLoss (AFIsingKS.toGraph M) S ≤ YS M S K := by
  unfold YS
  by_cases h : Bad M S K
  · rw [if_pos h, mul_one]
    have := matchLoss_le_card (AFIsingKS.toGraph M) S
    have : (0 : ℝ) ≤ ((isolatedSet (AFIsingKS.toGraph M) S).card : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [if_neg h, mul_zero, add_zero]
    simp only [Bad, not_or, not_lt] at h
    exact matchLoss_le _ _ (det_match M S K hK h.1 h.2.1 h.2.2.1 h.2.2.2)

lemma YS_nonneg (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : 0 ≤ YS M S K := by
  unfold YS; split_ifs <;> positivity

lemma card_iso_eq (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) :
    ((isolatedSet (AFIsingKS.toGraph M) S).card : ℝ) =
      ∑ v ∈ S, if v ∈ isolatedSet (AFIsingKS.toGraph M) S then (1 : ℝ) else 0 := by
  rw [sum_boole]
  congr 2
  rw [filter_mem_eq_inter, inter_eq_right.2]
  exact filter_subset _ _

lemma cmE_YS (S : Finset (Fin n)) (K : ℕ) :
    AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) =
      2 * ∑ v ∈ S, AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        v ∈ isolatedSet (AFIsingKS.toGraph M) S) +
      S.card * AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => Bad M S K) := by
  unfold AFIsingKS.cmE AFIsingKS.cmProb YS
  simp_rw [card_iso_eq]
  have h1 : ∑ M : AFIsingKS.Matching n d, ∑ v ∈ S,
      (if v ∈ isolatedSet (AFIsingKS.toGraph M) S then (1 : ℝ) else 0) =
      ∑ v ∈ S, ((univ.filter (fun M : AFIsingKS.Matching n d =>
        v ∈ isolatedSet (AFIsingKS.toGraph M) S)).card : ℝ) := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => by rw [sum_boole]
  have h2 : ∑ M : AFIsingKS.Matching n d, (if Bad M S K then (1 : ℝ) else 0) =
      ((univ.filter (fun M : AFIsingKS.Matching n d => Bad M S K)).card : ℝ) := by
    rw [sum_boole]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2, ← sum_div, add_div, mul_div_assoc,
    mul_div_assoc]
  congr 3
  refine sum_congr rfl fun v _ => ?_
  congr 2
  ext M; simp only [mem_filter]

lemma cmE_YS_triv (S : Finset (Fin n)) (K : ℕ) :
    AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤ 3 * n := by
  rw [cmE_YS]
  have hS : (S.card : ℝ) ≤ n := by
    have := card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
  have h1 : ∑ v ∈ S, AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      v ∈ isolatedSet (AFIsingKS.toGraph M) S) ≤ S.card := by
    calc _ ≤ ∑ v ∈ S, (1 : ℝ) := sum_le_sum fun v _ => cmProb_le_one _
      _ = S.card := by simp
  have h2 := cmProb_le_one (fun M : AFIsingKS.Matching n d => Bad M S K)
  have h3 : (S.card : ℝ) * AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => Bad M S K) ≤
      S.card := by
    have := Nat.cast_nonneg (α := ℝ) S.card
    nlinarith
  linarith

lemma cmE_YS_large (S : Finset (Fin n)) (K : ℕ) (Q D : ℝ) (hK : 2 ≤ K) (hS : 5 * K ≤ S.card)
    (hK4 : 4 * K ≤ n) (hd : 1 ≤ d) (hτQ : tauP n K S.card ≤ Q) (hQ1 : Q ≤ 1)
    (hx : (n : ℝ) * Q ^ d ≤ 1 / 2) (hy : 2 * exp 2 * d * n * Q ^ (d - 1) ≤ 1 / 4)
    (hD : exp 2 ≤ D) (hDd : D ≤ d) (hDn : D ≤ n) (hKD : 8 * n * log D / D ≤ K) :
    AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤
      n * (2 * Q ^ d + exp (-(16 * log n ^ 2)) + 8 * exp 2 * d * Q ^ (d - 1) +
        4 * d * n * Q ^ (2 * (d - 1))) := by
  have hn : 2 * K < n := by omega
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hn', hτ, -⟩ := tau_facts S K hK1 hn
  set τ := tauP n K S.card with hτdef
  have hS : (S.card : ℝ) ≤ n := by
    have := card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hsc : S.card ≤ n := by have := card_le_univ S; rwa [Fintype.card_fin] at this
  have hn1 : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ0 : 0 < Q := hτ.trans_le hτQ
  have hτd : τ ^ d ≤ Q ^ d := pow_le_pow_left₀ hτ.le hτQ d
  have hτd1 : τ ^ (d - 1) ≤ Q ^ (d - 1) := pow_le_pow_left₀ hτ.le hτQ _
  -- isolated vertices
  have hiso : ∑ v ∈ S, AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      v ∈ isolatedSet (AFIsingKS.toGraph M) S) ≤ S.card * Q ^ d := by
    calc _ ≤ ∑ v ∈ S, Q ^ d := sum_le_sum fun v hv =>
          (iso_prob () S K hK1 hn hd v hv).trans hτd
      _ = _ := by simp
  -- bad event
  have hbad : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => Bad M S K) ≤
      exp (-(16 * log n ^ 2)) + 8 * exp 2 * d * Q ^ (d - 1) + 4 * d * n * Q ^ (2 * (d - 1)) := by
    have e1 : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => Bad M S K) ≤
        AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => CutE M K ∨ (CongE M S K ∨ CompE M S K)) :=
      cmProb_mono fun M h => by
        rcases h with h | h
        · omega
        · exact h
    refine e1.trans ((cmProb_or_le _ _).trans ?_)
    have e2 := cmProb_or_le (fun M : AFIsingKS.Matching n d => CongE M S K)
      (fun M => CompE M S K)
    have hcut := (cut_prob (d := d) K hd hn1).trans
      (R_cut n K d D hD hDd hDn hKD (by omega))
    have hcong := (cong_prob (d := d) S K hK1 hn hd).trans
      (R_cong n K d S.card τ hsc hK4 hd hτ (hτQ.trans hQ1) hn1 (by
        have : 2 * exp 2 * d * n * τ ^ (d - 1) ≤ 2 * exp 2 * d * n * Q ^ (d - 1) := by gcongr
        linarith))
    have hcomp := (comp_prob (d := d) S K hK1 hn hd).trans
      (R_comp n K d S.card τ hsc hK4 hd hτ hn1 (by
        have : (n : ℝ) * τ ^ d ≤ n * Q ^ d := by gcongr
        linarith))
    have hc2 : 4 * d * n * τ ^ (2 * d) / τ ^ 2 ≤ 4 * d * n * Q ^ (2 * (d - 1)) := by
      have : τ ^ (2 * d) = τ ^ (2 * (d - 1)) * τ ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_div_assoc, mul_div_assoc, div_self (by positivity), mul_one]
      gcongr
    have hc3 : 8 * exp 2 * d * τ ^ (d - 1) ≤ 8 * exp 2 * d * Q ^ (d - 1) := by gcongr
    linarith
  rw [cmE_YS]
  have hb0 := cmProb_nonneg (fun M : AFIsingKS.Matching n d => Bad M S K)
  have hB0 : 0 ≤ exp (-(16 * log n ^ 2)) + 8 * exp 2 * d * Q ^ (d - 1) +
      4 * d * n * Q ^ (2 * (d - 1)) := by positivity
  have hQd : 0 ≤ Q ^ d := by positivity
  calc 2 * ∑ v ∈ S, AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        v ∈ isolatedSet (AFIsingKS.toGraph M) S) +
        S.card * AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => Bad M S K)
      ≤ 2 * (S.card * Q ^ d) + S.card * (exp (-(16 * log n ^ 2)) +
          8 * exp 2 * d * Q ^ (d - 1) + 4 * d * n * Q ^ (2 * (d - 1))) := by
        gcongr
    _ ≤ 2 * (n * Q ^ d) + n * (exp (-(16 * log n ^ 2)) +
          8 * exp 2 * d * Q ^ (d - 1) + 4 * d * n * Q ^ (2 * (d - 1))) := by
        gcongr
    _ = _ := by ring

end RandRegSparse.T43



namespace RandRegSparse.T43

open Finset Real RandRegSparse.R43 Filter
open scoped Classical

variable {n d : ℕ}

lemma cmE_sum (w : Finset (Fin n) → ℝ) (X : AFIsingKS.Matching n d → Finset (Fin n) → ℝ) :
    AFIsingKS.cmE (K := ℝ) (fun M => ∑ S, w S * X M S) =
      ∑ S, w S * AFIsingKS.cmE (K := ℝ) (fun M => X M S) := by
  unfold AFIsingKS.cmE
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, mul_div_assoc]

lemma cmE_mono {X Y : AFIsingKS.Matching n d → ℝ} (h : ∀ M, X M ≤ Y M) :
    AFIsingKS.cmE (K := ℝ) X ≤ AFIsingKS.cmE (K := ℝ) Y := by
  unfold AFIsingKS.cmE
  exact div_le_div_of_nonneg_right (sum_le_sum fun M _ => h M) (Nat.cast_nonneg _)

lemma matchingLoss_eq (p : ℝ) (G : SimpleGraph (Fin n)) :
    SparseMatchingDesign.matchingLoss p ⊤ G =
      ∑ S, SparseMatchingDesign.survivalWeight n p S * matchLoss G S := by
  unfold SparseMatchingDesign.matchingLoss SparseMatchingDesign.expectedMatchingSize
    SparseMatchingDesign.expectation matchLoss
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  ring

lemma markov (Y : AFIsingKS.Matching n d → ℝ) (hY : ∀ M, 0 ≤ Y M) (t : ℝ) (ht : 0 < t) :
    AFIsingKS.cmProb (fun M => t < Y M) ≤ AFIsingKS.cmE (K := ℝ) Y / t := by
  unfold AFIsingKS.cmProb AFIsingKS.cmE
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ ht]
  calc ((univ.filter (fun M => t < Y M)).card : ℝ) * t = ∑ M ∈ univ.filter (fun M => t < Y M), t := by
        simp
    _ ≤ ∑ M ∈ univ.filter (fun M => t < Y M), Y M := sum_le_sum fun M hM => (mem_filter.1 hM).2.le
    _ ≤ ∑ M, Y M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M _ _ => hY M

lemma cmProb_compl (P : AFIsingKS.Matching n d → Prop) (h : Even (n * d)) :
    AFIsingKS.cmProb P = 1 - AFIsingKS.cmProb (fun M => ¬ P M) := by
  unfold AFIsingKS.cmProb
  have hc : (0 : ℝ) < Fintype.card (AFIsingKS.Matching n d) := by
    exact_mod_cast card_matching_pos h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  have := card_filter_add_card_filter_not (s := (univ : Finset (AFIsingKS.Matching n d))) P
  rw [card_univ] at this
  rw [← this, Nat.cast_add]
  congr 2 <;> congr 1 <;> ext M <;> simp

/-- The expected total upper bound. -/
lemma EY_le (p η : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (K : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hlarge : ∀ S : Finset (Fin n), (1 - η) * p * n ≤ S.card →
      AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤ n * B) :
    AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
        ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K) ≤
      n * B + 3 * n * exp (-(p * n * η ^ 2 / 4)) := by
  rw [cmE_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => (S.card : ℝ) < (1 - η) * p * n)]
  have hw := sw_nonneg n p hp0.le hp1
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) < (1 - η) * p * n),
      SparseMatchingDesign.survivalWeight n p S *
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤
      3 * n * exp (-(p * n * η ^ 2 / 4)) := by
    calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) < (1 - η) * p * n),
          SparseMatchingDesign.survivalWeight n p S * (3 * n) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (cmE_YS_triv S K) (hw S)
      _ = 3 * n * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) < (1 - η) * p * n),
          SparseMatchingDesign.survivalWeight n p S := by rw [← sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (chernoff n p η hp0 hp1 hη0 hη1) (by positivity)
  have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => ¬ (S.card : ℝ) < (1 - η) * p * n),
      SparseMatchingDesign.survivalWeight n p S *
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤ n * B := by
    calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => ¬ (S.card : ℝ) < (1 - η) * p * n),
          SparseMatchingDesign.survivalWeight n p S * (n * B) :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
            (hlarge S (not_lt.1 (mem_filter.1 hS).2)) (hw S)
      _ ≤ ∑ S, SparseMatchingDesign.survivalWeight n p S * (n * B) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
            mul_nonneg (hw S) (by positivity)
      _ = n * B := by rw [← sum_mul, sw_sum, one_mul]
  linarith

/-- Real bounds on `Q^d`. -/
lemma qd_bounds (δ b x d₀ : ℝ) (d : ℕ) (hx : 0 < x) (hb : 0 < b)
    (hbd : b * d₀ = (1 + δ / 2) * log x) (h1b : 1 / b ≤ d₀) (hd : d₀ ≤ d) :
    x * exp (-b) ^ d ≤ x ^ (-δ / 2) ∧ x * d * exp (-b) ^ d ≤ d₀ * x ^ (-δ / 2) := by
  have he : exp (-b) ^ d = exp (-(b * d)) := by rw [← exp_nat_mul]; ring_nf
  have hx2 : x * exp (-(b * d₀)) = x ^ (-δ / 2) := by
    rw [hbd, rpow_def_of_pos hx]
    conv_lhs => rw [show x = exp (log x) from (exp_log hx).symm]
    rw [← exp_add, exp_log hx]; ring_nf
  rw [he]
  constructor
  · calc x * exp (-(b * d)) ≤ x * exp (-(b * d₀)) := by
          gcongr
    _ = _ := hx2
  · have := xexp_anti hb h1b hd
    calc x * d * exp (-(b * d)) = x * ((d : ℝ) * exp (-(b * d))) := by ring
      _ ≤ x * (d₀ * exp (-(b * d₀))) := by gcongr
      _ = d₀ * (x * exp (-(b * d₀))) := by ring
      _ = _ := by rw [hx2]

set_option maxHeartbeats 1000000 in
theorem main_b (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
            SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)) ≤
          C * (n : ℝ) ^ (-δ / 8) ∧
        1 - C * (n : ℝ) ^ (-δ / 16) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ (n : ℝ) ^ (-δ / 16)) := by
  intro δ hδ
  set ℓ := Real.log (1 / (1 - p)) with hℓdef
  have hq0 : 0 < 1 - p := by linarith
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hqℓ : exp (-ℓ) = 1 - p := by
    rw [exp_neg, hℓdef, exp_log (by positivity)]; field_simp
  set b := ℓ * (1 + δ / 2) / (1 + δ) with hbdef
  have hb0 : 0 < b := by positivity
  have hbℓ : b < ℓ := by rw [hbdef, div_lt_iff₀ (by positivity)]; nlinarith
  set Q := exp (-b) with hQdef
  have hQ0 : 0 < Q := exp_pos _
  have hQ1 : Q < 1 := by rw [hQdef, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hQq : 1 - p < Q := by rw [← hqℓ, hQdef]; exact exp_lt_exp.2 (by linarith)
  set η := (Q - (1 - p)) / (2 * p) with hηdef
  have hη0 : 0 < η := by rw [hηdef]; apply div_pos <;> linarith
  have hη1 : η ≤ 1 := by rw [hηdef, div_le_iff₀ (by positivity)]; linarith
  set κ := min ((Q - (1 - p)) / 2 / 12) (min (((Q - (1 - p)) / 2) ^ 2 / 18)
      (min (1 / 8) (p / 10))) with hκdef
  have hκ : 0 < κ := by
    have : 0 < Q - (1 - p) := by linarith
    rw [hκdef]; apply lt_min (by positivity); apply lt_min (by positivity)
    apply lt_min (by norm_num) (by positivity)
  set c := p * η ^ 2 / 4 with hcdef
  have hc : 0 < c := by positivity
  have hev := asym δ ℓ b Q κ c hδ hℓ hb0 hQ0 hκ hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨6, by norm_num, N, fun n hn d hd hev2 => ?_⟩
  obtain ⟨A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12⟩ := hN n hn
  set x : ℝ := (n : ℝ) with hxdef
  set d₀ := (1 + δ) * log x / ℓ with hd₀def
  have hx0 : 0 < x := by linarith
  have hd1 : 1 ≤ d := by exact_mod_cast (A2.trans hd)
  set D := min (d : ℝ) x with hDdef
  have hDd₀ : d₀ ≤ D := le_min hd A5
  have hD2 : exp 2 ≤ D := A4.trans hDd₀
  have hD0 : 0 < D := (exp_pos 2).trans_le hD2
  have he12 : exp 1 ≤ exp 2 := exp_le_exp.2 (by norm_num)
  set K := ⌈8 * x * log D / D⌉₊ + 2 with hKdef
  have hK2 : 2 ≤ K := by omega
  have hlD : 0 ≤ log D := log_nonneg (by linarith [add_one_le_exp (2 : ℝ)])
  have harg : 0 ≤ 8 * x * log D / D := by positivity
  have hKD : 8 * x * log D / D ≤ K := by
    rw [hKdef]; push_cast; linarith [Nat.le_ceil (8 * x * log D / D)]
  have hKup : (K : ℝ) ≤ 8 * x * log D / D + 3 := by
    rw [hKdef]; push_cast; linarith [Nat.ceil_lt_add_one harg]
  have hlogD : log D / D ≤ log d₀ / d₀ :=
    log_div_self_antitoneOn (Set.mem_Ici.2 (he12.trans A4)) (Set.mem_Ici.2 (he12.trans hD2)) hDd₀
  have hKκ : (K : ℝ) ≤ κ * x := by
    have e1 : 8 * x * log D / D = x * (8 * (log D / D)) := by ring
    have e2 : 3 = x * (3 / x) := by field_simp
    have : (K : ℝ) ≤ x * (8 * (log d₀ / d₀) + 3 / x) := by
      have := mul_le_mul_of_nonneg_left hlogD (show 0 ≤ 8 * x by positivity)
      nlinarith
    calc (K : ℝ) ≤ x * (8 * (log d₀ / d₀) + 3 / x) := this
      _ ≤ x * κ := by
          apply mul_le_mul_of_nonneg_left _ hx0.le
          have : 8 * (log d₀ / d₀) = 8 * log d₀ / d₀ := by ring
          linarith
      _ = κ * x := by ring
  have hbd : b * d₀ = (1 + δ / 2) * log x := by
    rw [hbdef, hd₀def]; field_simp
  obtain ⟨Q1, Q2⟩ := qd_bounds δ b x d₀ d hx0 hb0 hbd A3 hd
  rw [← hQdef] at Q1 Q2
  have hQd1 : Q ^ (d - 1) = Q ^ d / Q := by
    rw [eq_div_iff hQ0.ne', ← pow_succ]; congr 1; omega
  have hQd0 : 0 ≤ Q ^ d := by positivity
  set B := 2 * Q ^ d + exp (-(16 * log x ^ 2)) + 8 * exp 2 * d * Q ^ (d - 1) +
    4 * d * x * Q ^ (2 * (d - 1)) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hlarge : ∀ S : Finset (Fin n), (1 - η) * p * x ≤ S.card →
      AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d => YS M S K) ≤ x * B := by
    intro S hS
    have hsx : (S.card : ℝ) ≤ x := by
      have := card_le_univ S; rw [Fintype.card_fin] at this
      rw [hxdef]; exact_mod_cast this
    obtain ⟨hτ, h5K, h4K⟩ := R_tau p Q x S.card K hp0 hp1 hQq hQ1 hx0 (Nat.cast_nonneg _) hsx
      hKκ hS
    have h5K' : 5 * K ≤ S.card := by exact_mod_cast h5K
    have h4K' : 4 * K ≤ n := by
      have h : ((4 * K : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; exact h4K
      exact_mod_cast h
    have hy : 2 * exp 2 * d * x * Q ^ (d - 1) ≤ 1 / 4 := by
      rw [hQd1]
      have : 2 * exp 2 * d * x * (Q ^ d / Q) = 2 * exp 2 * (x * d * Q ^ d) / Q := by ring
      rw [this]
      have : 2 * exp 2 * (x * d * Q ^ d) / Q ≤ 2 * exp 2 * (d₀ * x ^ (-δ / 2)) / Q := by gcongr
      have e : 2 * exp 2 * (d₀ * x ^ (-δ / 2)) / Q = 2 * exp 2 * d₀ * x ^ (-δ / 2) / Q := by ring
      linarith
    exact cmE_YS_large S K Q D hK2 h5K' h4K' hd1 (by unfold tauP; exact hτ) hQ1.le
      (Q1.trans A7) hy hD2 (min_le_left _ _) (min_le_right _ _) hKD
  have hEY := EY_le p η hp0 hp1.le hη0 hη1 K B hB0 hlarge
  -- the bound 6 x^{-δ/8}
  have hpow : x ^ (-δ / 2) ≤ x ^ (-δ / 8) := rpow_le_rpow_of_exponent_le A1 (by linarith)
  have hxB : x * B ≤ 5 * x ^ (-δ / 8) := by
    have t1 : x * (2 * Q ^ d) ≤ 2 * x ^ (-δ / 8) := by
      rw [show x * (2 * Q ^ d) = 2 * (x * Q ^ d) by ring]; linarith
    have t3 : x * (8 * exp 2 * d * Q ^ (d - 1)) ≤ x ^ (-δ / 8) := by
      rw [hQd1]
      have : x * (8 * exp 2 * d * (Q ^ d / Q)) = 8 * exp 2 / Q * (x * d * Q ^ d) := by ring
      rw [this]
      have : 8 * exp 2 / Q * (x * d * Q ^ d) ≤ 8 * exp 2 / Q * (d₀ * x ^ (-δ / 2)) := by gcongr
      have e : 8 * exp 2 / Q * (d₀ * x ^ (-δ / 2)) = 8 * exp 2 / Q * d₀ * x ^ (-δ / 2) := by ring
      linarith
    have t4 : x * (4 * d * x * Q ^ (2 * (d - 1))) ≤ x ^ (-δ / 8) := by
      rw [pow_mul', hQd1]
      have : x * (4 * d * x * (Q ^ d / Q) ^ 2) = 4 / Q ^ 2 * ((x * d * Q ^ d) * (x * Q ^ d)) := by
        field_simp
      rw [this]
      have h0 : 0 ≤ x * Q ^ d := by positivity
      have : 4 / Q ^ 2 * ((x * d * Q ^ d) * (x * Q ^ d)) ≤
          4 / Q ^ 2 * ((d₀ * x ^ (-δ / 2)) * x ^ (-δ / 2)) := by
        gcongr
      have e : 4 / Q ^ 2 * ((d₀ * x ^ (-δ / 2)) * x ^ (-δ / 2)) = 4 / Q ^ 2 * d₀ * x ^ (-δ) := by
        rw [mul_assoc d₀, ← rpow_add hx0]; ring_nf
      linarith
    have e : x * B = x * (2 * Q ^ d) + x * exp (-(16 * log x ^ 2)) +
        x * (8 * exp 2 * d * Q ^ (d - 1)) + x * (4 * d * x * Q ^ (2 * (d - 1))) := by
      rw [hBdef]; ring
    linarith
  have hch : 3 * x * exp (-(p * x * η ^ 2 / 4)) ≤ x ^ (-δ / 8) := by
    have : p * x * η ^ 2 / 4 = c * x := by rw [hcdef]; ring
    rw [this]; exact A12
  have hEY6 : AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
      ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K) ≤ 6 * x ^ (-δ / 8) := by
    linarith
  have hLY : ∀ M : AFIsingKS.Matching n d,
      SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤
        ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K := by
    intro M
    rw [matchingLoss_eq]
    exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (matchLoss_le_YS M S K hK2)
      (sw_nonneg n p hp0.le hp1.le S)
  have hYnn : ∀ M : AFIsingKS.Matching n d,
      0 ≤ ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K := fun M =>
    sum_nonneg fun S _ => mul_nonneg (sw_nonneg n p hp0.le hp1.le S) (YS_nonneg M S K)
  refine ⟨(cmE_mono hLY).trans hEY6, ?_⟩
  have ht : 0 < x ^ (-δ / 16) := rpow_pos_of_pos hx0 _
  rw [cmProb_compl _ hev2]
  have hm := markov _ hYnn _ ht
  have hmono : AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
      ¬ SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ x ^ (-δ / 16)) ≤
      AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
        x ^ (-δ / 16) < ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K) :=
    cmProb_mono fun M h => (not_le.1 h).trans_le (hLY M)
  have hdiv : 6 * x ^ (-δ / 8) / x ^ (-δ / 16) = 6 * x ^ (-δ / 16) := by
    rw [mul_div_assoc, ← rpow_sub hx0]; ring_nf
  have : AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
      ∑ S, SparseMatchingDesign.survivalWeight n p S * YS M S K) / x ^ (-δ / 16) ≤
      6 * x ^ (-δ / 8) / x ^ (-δ / 16) := div_le_div_of_nonneg_right hEY6 ht.le
  linarith

end RandRegSparse.T43


open RandRegSparse in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
        AFIsingKS.cmE (K := ℝ) (fun M : AFIsingKS.Matching n d =>
            SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M)) ≤
          C * (n : ℝ) ^ (-δ / 8) ∧
        1 - C * (n : ℝ) ^ (-δ / 16) ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ (n : ℝ) ^ (-δ / 16)) :=
  RandRegSparse.T43.main_b p hp0 hp1
