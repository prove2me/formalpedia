-- Prove2me | solution 1 for FrozenGapMacroPeriod.macro_period
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:22:49.525123+00:00
-- url     : https://prove2.me/submissions/8ca157ba-3728-4567-b14d-3f94555bb359

import Mathlib

/-!
# Macro period of an orbit through a window narrower than the denominator

Let `D > 0` and `A` be coprime integers, `b : Fin r → ℤ` intercepts that are pairwise
incongruent modulo `D`, and `x : ℤ → ℤ`, `t : ℤ → Fin r` integer entry sites and labels with
`D x_{j+1} = A x_j + b(t_j)`, all sites within distance `< D` of each other.  Main result
(`macro_period`): equal current labels force equal next labels, and if the labels are periodic
they have a period `q` with `1 ≤ q ≤ r`.

Proof.  If `t_i = t_j`, then `D (x_{i+1} - x_{j+1}) = A (x_i - x_j)`, so `D ∣ x_i - x_j`, hence
`x_i = x_j` (window), hence `x_{i+1} = x_{j+1}`; then `b(t_{i+1}) - b(t_{j+1}) =
D (x_{i+2} - x_{j+2})`, so `t_{i+1} = t_{j+1}` by residue injectivity.  Among `t_0, …, t_r` two
labels agree; their distance `q ≤ r` is a period from that point on, and periodicity of `t`
transports it to all indices.

This is the structural part of the r5 macro-period argument: the window and residue
hypotheses are kept explicit.  Residue injectivity cannot be weakened to injectivity of `b`
(`A = 1`, `D = 2`, `b = (0, 2, -1)`, `x = (0,0,0,1)`, `t = (0,0,1,2)` is a counterexample).
-/

namespace FrozenGapMacroPeriod

theorem dvd_of_dvd_mul_coprime {A D z : ℤ} (hcop : IsCoprime A D) (hdiv : D ∣ A * z) :
    D ∣ z :=
  hcop.symm.dvd_of_dvd_mul_left hdiv

theorem eq_of_dvd_of_abs_lt {D z : ℤ} (hdiv : D ∣ z) (habs : |z| < D) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd hdiv habs

/-- Equal labels give equal entry sites. -/
theorem same_label_same_site {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j)) {i j : ℤ} (hij : t i = t j) :
    x i = x j := by
  have hdiff : D * (x (i + 1) - x (j + 1)) = A * (x i - x j) := by
    have h1 := hstep i
    have h2 := hstep j
    rw [hij] at h1
    linear_combination h1 - h2
  have hdivX : D ∣ x i - x j := dvd_of_dvd_mul_coprime hcop ⟨_, hdiff.symm⟩
  exact sub_eq_zero.mp (eq_of_dvd_of_abs_lt hdivX (hwidth i j))

/-- Equal entry sites give equal labels. -/
theorem same_site_same_label {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j)) {i j : ℤ} (hij : x i = x j) :
    t i = t j := by
  apply hbmod
  refine ⟨x (i + 1) - x (j + 1), ?_⟩
  have h1 := hstep i
  have h2 := hstep j
  rw [hij] at h1
  linear_combination h2 - h1

/-- The next label is determined by the current one. -/
theorem next_label_determined {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c) :
    ∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1) := by
  intro i j hij
  have hsite := same_label_same_site x t A D b hcop hwidth hstep hij
  have hmul : D * x (i + 1) = D * x (j + 1) := by
    rw [hstep i, hstep j, hsite, hij]
  exact same_site_same_label x t A D b hbmod hstep (mul_left_cancel₀ (ne_of_gt hD) hmul)

/-- A label sequence with a deterministic successor and some period has a period `≤ r`. -/
theorem period_le_card {r : ℕ} (t : ℤ → Fin r) (N : ℕ) (hN : 0 < N)
    (hper : ∀ m : ℤ, t (m + N) = t m)
    (hnext : ∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by
  -- two of `t 0, …, t r` agree
  obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (r + 1) => t (k.val : ℤ)) (by simp)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  obtain ⟨i, j, hij, hteq, hj⟩ : ∃ i j : ℕ, i < j ∧ t (i : ℤ) = t (j : ℤ) ∧ j ≤ r := by
    rcases Nat.lt_or_gt_of_ne hac' with h | h
    · exact ⟨a.val, c.val, h, heq, Nat.lt_succ_iff.mp c.isLt⟩
    · exact ⟨c.val, a.val, h, heq.symm, Nat.lt_succ_iff.mp a.isLt⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  have htail : ∀ k : ℕ, t ((i : ℤ) + k) = t ((j : ℤ) + k) := by
    intro k
    induction k with
    | zero => simpa using hteq
    | succ k ih =>
      have := hnext _ _ ih
      push_cast
      rw [← add_assoc, ← add_assoc]
      exact this
  have hshift : ∀ (m : ℤ) (s : ℕ), t (m + (s : ℤ) * N) = t m := by
    intro m s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show m + ((s + 1 : ℕ) : ℤ) * N = (m + (s : ℤ) * N) + N by push_cast; ring, hper, ih]
  intro m
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (i : ℤ) ≤ m + (s : ℤ) * N := by
    refine ⟨(i - m).toNat, ?_⟩
    have h1 : (i : ℤ) - m ≤ ((i - m).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((i - m).toNat : ℤ) ≤ ((i - m).toNat : ℤ) * N := by
      have : (1 : ℤ) ≤ N := by exact_mod_cast hN
      have h0 : (0 : ℤ) ≤ ((i - m).toNat : ℤ) := by positivity
      nlinarith
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + (s : ℤ) * N = (i : ℤ) + k :=
    ⟨(m + (s : ℤ) * N - i).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
  have h1 := hshift (m + ((j - i : ℕ) : ℤ)) s
  have h2 := hshift m s
  rw [← h1, ← h2, show m + ((j - i : ℕ) : ℤ) + (s : ℤ) * N = (j : ℤ) + k by
    rw [Nat.cast_sub hij.le]; linarith, hk]
  exact (htail k).symm

/-- **Macro period.**  Coprime `A`, `D > 0`, intercepts pairwise incongruent modulo `D`, an
integer orbit `D x_{j+1} = A x_j + b(t_j)` inside a window of width `< D`: the next label is a
function of the current label, and an `N`-periodic label sequence has a period between `1`
and `r`. -/
theorem macro_period {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (N : ℕ) (hN : 0 < N) (hper : ∀ m : ℤ, t (m + N) = t m) :
    (∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) ∧
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by
  have hnext := next_label_determined x t A D b hD hcop hwidth hstep hbmod
  exact ⟨hnext, period_le_card t N hN hper hnext⟩

/-- Non-vacuity: `A = 1`, `D = 5`, `b = (9, 3)`, the two-cycle `x = (1, 2)`, `t = (0, 1)`. -/
example :
    (0 : ℤ) < 5 ∧ IsCoprime (1 : ℤ) 5 ∧
    (∀ i j : ℤ, |(if i % 2 = 0 then (1 : ℤ) else 2) - (if j % 2 = 0 then 1 else 2)| < 5) ∧
    (∀ j : ℤ, 5 * (if (j + 1) % 2 = 0 then (1 : ℤ) else 2) =
      1 * (if j % 2 = 0 then 1 else 2) +
        (fun a : Fin 2 => if a = 0 then (9 : ℤ) else 3)
          (if j % 2 = 0 then (0 : Fin 2) else 1)) ∧
    (∀ a c : Fin 2, (5 : ℤ) ∣ (fun a : Fin 2 => if a = 0 then (9 : ℤ) else 3) a -
      (fun a : Fin 2 => if a = 0 then (9 : ℤ) else 3) c → a = c) ∧
    (∀ m : ℤ, (if (m + (2 : ℕ)) % 2 = 0 then (0 : Fin 2) else 1) =
      if m % 2 = 0 then (0 : Fin 2) else 1) := by
  refine ⟨by norm_num, isCoprime_one_left, ?_, ?_, ?_, ?_⟩
  · intro i j
    split_ifs <;> norm_num
  · intro j
    have h : (j + 1) % 2 = 0 ↔ ¬ j % 2 = 0 := by omega
    by_cases hj : j % 2 = 0
    · rw [if_neg (by rw [h]; exact not_not.mpr hj), if_pos hj, if_pos hj]
      norm_num
    · rw [if_pos (h.mpr hj), if_neg hj, if_neg hj]
      norm_num
  · intro a c h
    fin_cases a <;> fin_cases c <;> first | rfl | norm_num at h
  · intro m
    have h : (m + ((2 : ℕ) : ℤ)) % 2 = m % 2 := by push_cast; omega
    rw [h]

end FrozenGapMacroPeriod

theorem solution {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (N : ℕ) (hN : 0 < N) (hper : ∀ m : ℤ, t (m + N) = t m) :
    (∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) ∧
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m :=
  FrozenGapMacroPeriod.macro_period x t A D b hD hcop hwidth hstep hbmod N hN hper
