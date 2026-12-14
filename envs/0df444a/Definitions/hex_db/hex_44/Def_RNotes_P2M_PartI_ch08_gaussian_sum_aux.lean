-- Prove2me | Definitions.hex_db.hex_44.Def_RNotes_P2M_PartI_ch08_gaussian_sum_aux
-- name    : RNotes_P2M_PartI_ch08_gaussian_sum_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:25:45.905669+00:00
-- url     : https://prove2.me/theorems/db44e614-cab4-54de-81cc-cb3c020e3274
-- title:
--   Lost Notebook formalization support module P2M.PartI.ch08_gaussian_sum_aux
-- statement:
--   Support module `RNotes.P2M.PartI.ch08_gaussian_sum_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.ch08_gaussian_sum_aux of the rnote repository at d8d674d3.

import Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helpers for `lemma_8_2_2` and `lemma_8_2_3` (Gaussian formulas).

Power-series argument: `F_n = q^{n(n+1)/2} X^{n+1} A_n B_n` where
`A_n = (-X; q)_{n+1}`, `B_n = 1/(-X^3; q^3)_{n+1}`, and the term recurrence
`(1 - X + X^2) F_{n+1} = X rescale q F_n`.  The coefficient of `X^{N+2}` gives
the continuant recurrence of `ch08PQ0`.  No analysis is used.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open scoped BigOperators

noncomputable section

abbrev gB {R : Type*} [CommSemiring R] (q : R) : ℕ → ℕ → R :=
  RNotes.Upstream.gaussianBinomial q

/-- `tri n = n(n+1)/2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- `btri r = r(r-1)/2`. -/
def btri (r : ℕ) : ℕ := r * (r - 1) / 2

/-- The coefficient sequence of `A_n = (-X; q)_{n+1}`. -/
def alpha82 (q : ℂ) (n r : ℕ) : ℂ := q ^ btri r * gB q (n + 1) r

/-- The coefficient sequence of `B_n = 1/(-X^3; q^3)_{n+1}`. -/
def beta' (q : ℂ) (n j : ℕ) : ℂ :=
  if j % 3 = 0 then (-1 : ℂ) ^ (j / 3) * gB (q ^ 3) (n + j / 3) (j / 3) else 0

/-- `A_n = (-X; q)_{n+1}` as a power series. -/
def Aser (q : ℂ) (n : ℕ) : PowerSeries ℂ := PowerSeries.mk (alpha82 q n)

/-- `B_n = 1/(-X^3; q^3)_{n+1}` as a power series. -/
def Bser (q : ℂ) (n : ℕ) : PowerSeries ℂ := PowerSeries.mk (beta' q n)

/-- `F_n = q^{n(n+1)/2} X^{n+1} A_n B_n`. -/
def Fser (q : ℂ) (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.C (q ^ tri n) * PowerSeries.X ^ (n + 1) * Aser q n * Bser q n

/-- `Φ_n = (1 - q^n X) F_n`. -/
def Phi82 (q : ℂ) (n : ℕ) : PowerSeries ℂ :=
  (1 - PowerSeries.C (q ^ n) * PowerSeries.X) * Fser q n

/-- `S_F N = ∑_{n ≤ N} [X^N] F_n`. -/
def SF (q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (Fser q n)

/-- `S_Φ N = ∑_{n ≤ N} [X^N] Φ_n`. -/
def SPhi82 (q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (Phi82 q n)

/-! ## G0. Bridges. -/

/-- `qPoch p p n = finiteQPochhammer p n`. -/
theorem qPoch_self_eq (p : ℂ) (n : ℕ) :
    qPoch p p n = RNotes.Upstream.finiteQPochhammer p n := by
  have h1 : qPoch p p n = RNotesQseries.qPoch p p n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [qPoch, Finset.prod_range_succ]
      rw [show (∏ k ∈ Finset.range n, (1 - p * p ^ k)) = qPoch p p n by rw [qPoch]]
      rw [ih, RNotesQseries.qPoch_succ]
  rw [h1, RNotesQseries.qPoch_q_eq_qPochhammer]

/-- `(q; q)_n ≠ 0` for `‖q‖ < 1`. -/
theorem qPoch_self_ne_zero (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch q q n ≠ 0 := by
  change (∏ k ∈ Finset.range n, (1 - q * q ^ k)) ≠ 0
  rw [← finiteQPoch_eq_prod_range]
  exact finiteEulerPochhammer_ne_zero q hq n

/-- `ch08Gaussian p (m : ℤ) k = gB p m k` for `‖p‖ < 1`. -/
theorem ch08Gaussian_eq_gB (hp : ‖p‖ < 1) (m k : ℕ) :
    ch08Gaussian p (m : ℤ) k = gB p m k := by
  by_cases hk : k ≤ m
  · have hz : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hzk : (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast hk
    have hif : 0 ≤ (m : ℤ) ∧ (k : ℤ) ≤ (m : ℤ) := ⟨hz, hzk⟩
    rw [ch08Gaussian, if_pos hif, Int.toNat_natCast]
    have hq0 : qPoch p p k ≠ 0 := qPoch_self_ne_zero hp k
    have hq1 : qPoch p p (m - k) ≠ 0 := qPoch_self_ne_zero hp (m - k)
    have hq0' : RNotes.Upstream.finiteQPochhammer p k ≠ 0 := by rwa [← qPoch_self_eq]
    have hq1' : RNotes.Upstream.finiteQPochhammer p (m - k) ≠ 0 := by rwa [← qPoch_self_eq]
    rw [qPoch_self_eq, qPoch_self_eq, qPoch_self_eq]
    rw [gB]
    rw [div_eq_iff (mul_ne_zero hq0' hq1')]
    have h := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer p m k hk
    -- h : gB p m k * finiteQPochhammer p k * finiteQPochhammer p (m-k) = finiteQPochhammer p m
    linear_combination h.symm
  · have hz : (0 : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.zero_le m
    have hzk : ¬ (k : ℤ) ≤ (m : ℤ) := by
      have : (m : ℤ) < (k : ℤ) := by exact_mod_cast (Nat.not_le.mp hk)
      omega
    rw [ch08Gaussian, if_neg (not_and.mpr (fun _ h2 => hzk h2))]
    exact (RNotes.Upstream.gaussianBinomial_eq_zero_of_lt p (Nat.not_le.mp hk)).symm

/-- `ch08Gaussian p u n = 0` when `u < n`. -/
theorem ch08Gaussian_neg (p : ℂ) (u : ℤ) (n : ℕ) (h : u < n) :
    ch08Gaussian p u n = 0 := by
  rw [ch08Gaussian, if_neg]
  intro hc
  exact (not_le_of_gt h) hc.2

/-- The recurrence for `ch08PQ0`. -/
theorem ch08PQ0_succ_succ (q : ℂ) (n : ℕ) :
    ch08PQ0 q (n + 2) =
      ((1 + q ^ (n + 1)) * (ch08PQ0 q (n + 1)).1 - (ch08PQ0 q n).1,
       (1 + q ^ (n + 1)) * (ch08PQ0 q (n + 1)).2 - (ch08PQ0 q n).2) := rfl

/-- `ch08P q 0 N = (ch08PQ0 q N).1`. -/
theorem ch08P_zero (q : ℂ) (N : ℕ) : ch08P q 0 N = (ch08PQ0 q N).1 := by
  unfold ch08P
  split_ifs with h
  · rfl
  · simp

/-- `ch08Q q 0 N = (ch08PQ0 q N).2`. -/
theorem ch08Q_zero (q : ℂ) (N : ℕ) : ch08Q q 0 N = (ch08PQ0 q N).2 := by
  unfold ch08Q
  split_ifs with h
  · rfl
  · simp

/-! ## G1. Small power-series facts. -/

/-- `rescale a (C b) = C b`. -/
theorem rescale_C' (a b : ℂ) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst n; simp
  · simp [hn]

/-- Coefficient of `(1 - X + X^2) * Ψ` at `N+2`. -/
theorem coeff_one_sub_X_add_X_sq (Ψ : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff (N + 2) ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ) =
      PowerSeries.coeff (N + 2) Ψ - PowerSeries.coeff (N + 1) Ψ +
        PowerSeries.coeff N Ψ := by
  rw [show (1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ =
      Ψ - PowerSeries.X * Ψ + PowerSeries.X ^ 2 * Ψ by ring]
  simp only [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul]

/-- Coefficient of `X * rescale q Ψ` at `N+1`. -/
theorem coeff_X_mul_rescale (q : ℂ) (Ψ : PowerSeries ℂ) (N : ℕ) :
    PowerSeries.coeff (N + 1) (PowerSeries.X * PowerSeries.rescale q Ψ) =
      q ^ N * PowerSeries.coeff N Ψ := by
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale]

/-! ## G2. The two Pascal facts. -/

/-- `Aser q 0 = 1 + X`. -/
theorem Aser_zero (q : ℂ) : Aser q 0 = 1 + PowerSeries.X := by
  ext r
  simp only [Aser, PowerSeries.coeff_mk, alpha82, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  by_cases hr : r = 0
  · subst r; simp [btri]
  by_cases hr1 : r = 1
  · subst r; simp [btri]
  · have hr2 : 1 < r := by omega
    have hg : gB q 1 r = 0 := RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q hr2
    simp [hr, hr1, hg]

/-- `Aser q (n+1) = (1 + X) * rescale q (Aser q n)`. -/
theorem Aser_succ (q : ℂ) (n : ℕ) :
    Aser q (n + 1) = (1 + PowerSeries.X) * PowerSeries.rescale q (Aser q n) := by
  ext r
  rw [show (1 + PowerSeries.X) * PowerSeries.rescale q (Aser q n) =
      PowerSeries.rescale q (Aser q n) +
        PowerSeries.X ^ 1 * PowerSeries.rescale q (Aser q n) by ring,
    map_add, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_rescale, Aser, PowerSeries.coeff_mk, alpha82]
  cases r with
  | zero => simp [btri]
  | succ s =>
    rw [if_pos (by omega : 1 ≤ s + 1), Nat.add_sub_cancel]
    have hb : btri (s + 1) = btri s + s := Nat.triangle_succ s
    rw [hb]
    by_cases hs : s ≤ n + 1
    · have hp : gB q (n + 1 + 1) (s + 1) =
          q ^ (s + 1) * gB q (n + 1) (s + 1) + gB q (n + 1) s :=
        RNotes.Upstream.gaussianBinomial_pascal q (n + 1) s hs
      rw [hp]
      ring
    · have h1 : gB q (n + 1 + 1) (s + 1) = 0 :=
        RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)
      have h2 : gB q (n + 1) (s + 1) = 0 :=
        RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)
      have h3 : gB q (n + 1) s = 0 :=
        RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega)
      rw [h1, h2, h3]
      ring

/-- `(1 + X^3) * Bser q 0 = 1`. -/
theorem Bser_zero_mul (q : ℂ) : (1 + PowerSeries.X ^ 3) * Bser q 0 = 1 := by
  ext j
  rw [show (1 + PowerSeries.X ^ 3) * Bser q 0 =
      Bser q 0 + PowerSeries.X ^ 3 * Bser q 0 by ring,
    map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [Bser, PowerSeries.coeff_mk]
  unfold beta'
  have hg : ∀ k : ℕ, gB (q ^ 3) k k = 1 := fun k =>
    RNotesQseries.PartI.Ch03.gaussianBinom_self _ k
  by_cases hj : j % 3 = 0
  · by_cases h3 : 3 ≤ j
    · obtain ⟨m, rfl⟩ : ∃ m, j = 3 * m + 3 := ⟨(j - 3) / 3, by omega⟩
      have e1 : (3 * m + 3) / 3 = m + 1 := by omega
      have e2 : (3 * m + 3 - 3) / 3 = m := by omega
      have e3 : (3 * m + 3 - 3) % 3 = 0 := by omega
      rw [if_pos hj, if_pos h3, if_pos e3, if_neg (by omega : ¬ (3 * m + 3 = 0)),
        e1, e2, Nat.zero_add, Nat.zero_add, hg, hg]
      ring
    · obtain rfl : j = 0 := by omega
      simp
  · have hj0 : ¬ (j = 0) := by omega
    rw [if_neg hj, if_neg hj0]
    by_cases h3 : 3 ≤ j
    · rw [if_pos h3, if_neg (by omega : ¬ ((j - 3) % 3 = 0))]
      simp
    · rw [if_neg h3]
      simp

/-- `(1 + X^3) * Bser q (n+1) = rescale q (Bser q n)`. -/
theorem Bser_succ (q : ℂ) (n : ℕ) :
    (1 + PowerSeries.X ^ 3) * Bser q (n + 1) = PowerSeries.rescale q (Bser q n) := by
  ext j
  rw [show (1 + PowerSeries.X ^ 3) * Bser q (n + 1) =
      Bser q (n + 1) + PowerSeries.X ^ 3 * Bser q (n + 1) by ring,
    map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_rescale]
  simp only [Bser, PowerSeries.coeff_mk]
  unfold beta'
  by_cases hj : j % 3 = 0
  · by_cases h3 : 3 ≤ j
    · obtain ⟨m, rfl⟩ : ∃ m, j = 3 * m + 3 := ⟨(j - 3) / 3, by omega⟩
      have e1 : (3 * m + 3) / 3 = m + 1 := by omega
      have e2 : (3 * m + 3 - 3) / 3 = m := by omega
      have e3 : (3 * m + 3 - 3) % 3 = 0 := by omega
      rw [if_pos hj, if_pos hj, if_pos h3, if_pos e3, e1, e2]
      have hpas : gB (q ^ 3) (n + 1 + (m + 1)) (m + 1) =
          (q ^ 3) ^ (m + 1) * gB (q ^ 3) (n + (m + 1)) (m + 1) +
            gB (q ^ 3) (n + 1 + m) m := by
        have h := RNotes.Upstream.gaussianBinomial_pascal (q ^ 3) (n + m + 1) m (by omega)
        rw [show n + 1 + (m + 1) = n + m + 1 + 1 by ring,
          show n + (m + 1) = n + m + 1 by ring, show n + 1 + m = n + m + 1 by ring]
        exact h
      rw [hpas, show q ^ (3 * m + 3) = (q ^ 3) ^ (m + 1) by ring]
      ring
    · obtain rfl : j = 0 := by omega
      simp
  · rw [if_neg hj, if_neg hj]
    by_cases h3 : 3 ≤ j
    · rw [if_pos h3, if_neg (by omega : ¬ ((j - 3) % 3 = 0))]
      simp
    · rw [if_neg h3]
      simp

/-! ## G3. Term recurrence. -/

/-- `(1 - X + X^2) * Fser q 0 = X`. -/
theorem Fser_zero (q : ℂ) :
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q 0 = PowerSeries.X := by
  unfold Fser
  simp only [tri, Nat.zero_mul, Nat.zero_add, Nat.zero_div, pow_zero, pow_one,
    Aser_zero, map_one, one_mul]
  calc
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X * (1 + PowerSeries.X) * Bser q 0)
        = PowerSeries.X * ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X)) *
            Bser q 0 := by ring
    _ = PowerSeries.X * (1 + PowerSeries.X ^ 3) * Bser q 0 := by ring
    _ = PowerSeries.X * ((1 + PowerSeries.X ^ 3) * Bser q 0) := by ring
    _ = PowerSeries.X := by rw [Bser_zero_mul]; simp

/-- `(1 - X + X^2) * Fser q (n+1) = X * rescale q (Fser q n)`. -/
theorem Fser_succ (q : ℂ) (n : ℕ) :
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q (n + 1) =
      PowerSeries.X * PowerSeries.rescale q (Fser q n) := by
  have hrescale : PowerSeries.rescale q (Fser q n) =
      PowerSeries.C (q ^ tri n) * (PowerSeries.C q * PowerSeries.X) ^ (n + 1) *
        PowerSeries.rescale q (Aser q n) * PowerSeries.rescale q (Bser q n) := by
    unfold Fser
    simp only [map_mul, map_pow, rescale_C', PowerSeries.rescale_X]
  calc
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q (n + 1)
        = PowerSeries.C (q ^ tri (n + 1)) * PowerSeries.X ^ (n + 1 + 1) *
            PowerSeries.rescale q (Aser q n) *
            ((1 + PowerSeries.X ^ 3) * Bser q (n + 1)) := by
          rw [Fser, Aser_succ]
          ring
    _ = PowerSeries.C (q ^ tri (n + 1)) * PowerSeries.X ^ (n + 1 + 1) *
          PowerSeries.rescale q (Aser q n) * PowerSeries.rescale q (Bser q n) := by
          rw [Bser_succ]
    _ = PowerSeries.X * PowerSeries.rescale q (Fser q n) := by
          have htri : tri (n + 1) = tri n + (n + 1) := by
            unfold tri
            have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
            rw [h, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
          rw [hrescale, htri, pow_add q (tri n) (n + 1), mul_pow]
          simp only [map_mul, map_pow]
          ring

/-- `(1 - X + X^2) * Phi82 q 0 = X - X^2`. -/
theorem Phi82_zero (q : ℂ) :
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * Phi82 q 0 =
      PowerSeries.X - PowerSeries.X ^ 2 := by
  unfold Phi82
  simp only [pow_zero, map_one, one_mul]
  rw [show (1 - PowerSeries.X + PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * Fser q 0) =
      (1 - PowerSeries.X) * ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q 0) by ring]
  rw [Fser_zero]
  ring

/-- `(1 - X + X^2) * Phi82 q (n+1) = X * rescale q (Phi82 q n)`. -/
theorem Phi82_succ (q : ℂ) (n : ℕ) :
    (1 - PowerSeries.X + PowerSeries.X ^ 2) * Phi82 q (n + 1) =
      PowerSeries.X * PowerSeries.rescale q (Phi82 q n) := by
  unfold Phi82
  have hrescale : PowerSeries.rescale q ((1 - PowerSeries.C (q ^ n) * PowerSeries.X) * Fser q n) =
      (1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) *
        PowerSeries.rescale q (Fser q n) := by
    simp only [map_mul, map_sub, map_one, map_pow, rescale_C', PowerSeries.rescale_X]
    ring
  rw [hrescale]
  rw [show (1 - PowerSeries.X + PowerSeries.X ^ 2) *
      ((1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) * Fser q (n + 1)) =
      (1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) *
        ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q (n + 1)) by ring]
  rw [Fser_succ]
  ring

/-- `coeff m (Fser q n) = 0` for `m ≤ n`. -/
theorem coeff_Fser_le (q : ℂ) (n m : ℕ) (h : m ≤ n) :
    PowerSeries.coeff m (Fser q n) = 0 := by
  unfold Fser
  rw [show PowerSeries.C (q ^ tri n) * PowerSeries.X ^ (n + 1) * Aser q n * Bser q n =
      PowerSeries.X ^ (n + 1) * (PowerSeries.C (q ^ tri n) * Aser q n * Bser q n) by ring]
  rw [PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by omega)]

/-! ## G4. Generic three-term recurrence of the column sums. -/

theorem colsum_rec (q : ℂ) (Ψ : ℕ → PowerSeries ℂ)
    (hsucc : ∀ n, (1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ (n + 1) =
      PowerSeries.X * PowerSeries.rescale q (Ψ n))
    (hlow : ∀ n m, m ≤ n → PowerSeries.coeff m (Ψ n) = 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff (N + 2) (Ψ n)) =
      (1 + q ^ (N + 1)) * (∑ n ∈ Finset.range (N + 2), PowerSeries.coeff (N + 1) (Ψ n))
        - (∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (Ψ n))
        + PowerSeries.coeff (N + 2) ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ 0) := by
  have hS : (∑ n ∈ Finset.range (N + 3),
        (PowerSeries.coeff (N + 2) (Ψ n) - PowerSeries.coeff (N + 1) (Ψ n) +
          PowerSeries.coeff N (Ψ n))) =
      PowerSeries.coeff (N + 2) ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ 0) +
        q ^ (N + 1) * (∑ k ∈ Finset.range (N + 2), PowerSeries.coeff (N + 1) (Ψ k)) := by
    have hfirst : PowerSeries.coeff (N + 2) (Ψ 0) - PowerSeries.coeff (N + 1) (Ψ 0) +
        PowerSeries.coeff N (Ψ 0) =
        PowerSeries.coeff (N + 2) ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ 0) :=
      (coeff_one_sub_X_add_X_sq (Ψ 0) N).symm
    rw [Finset.sum_range_succ', hfirst,
      add_comm _ (PowerSeries.coeff (N + 2) ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Ψ 0))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := coeff_one_sub_X_add_X_sq (Ψ (k + 1)) N
    rw [hsucc k] at h1
    rw [← h1]
    exact coeff_X_mul_rescale q (Ψ k) (N + 1)
  have hA : (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff (N + 2) (Ψ n)) =
      (∑ n ∈ Finset.range (N + 3),
        (PowerSeries.coeff (N + 2) (Ψ n) - PowerSeries.coeff (N + 1) (Ψ n) +
          PowerSeries.coeff N (Ψ n))) +
        (∑ n ∈ Finset.range (N + 2), PowerSeries.coeff (N + 1) (Ψ n)) -
        (∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (Ψ n)) := by
    have h1 : (∑ n ∈ Finset.range (N + 3),
        (PowerSeries.coeff (N + 2) (Ψ n) - PowerSeries.coeff (N + 1) (Ψ n) +
          PowerSeries.coeff N (Ψ n))) =
        (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff (N + 2) (Ψ n)) -
          (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff (N + 1) (Ψ n)) +
          (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff N (Ψ n)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff (N + 1) (Ψ n)) =
        (∑ n ∈ Finset.range (N + 2), PowerSeries.coeff (N + 1) (Ψ n)) := by
      rw [Finset.sum_range_succ, hlow (N + 2) (N + 1) (by omega)]
      simp
    have h3 : (∑ n ∈ Finset.range (N + 3), PowerSeries.coeff N (Ψ n)) =
        (∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (Ψ n)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        hlow (N + 2) N (by omega), hlow (N + 1) N (by omega)]
      simp
    rw [h1, h2, h3]
    ring
  rw [hA, hS]
  ring

/-! ## G5. The column sums are the continuants. -/

/-- `S_F N = (ch08PQ0 q N).1`. -/
theorem SF_eq (q : ℂ) (N : ℕ) : SF q N = (ch08PQ0 q N).1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | N
    · simp [SF, Fser, Aser, Bser, alpha82, beta', tri, btri, ch08PQ0]
    · show SF q 1 = (ch08PQ0 q 1).1
      have hF1 : PowerSeries.coeff 1 (Fser q 1) = 0 := coeff_Fser_le q 1 1 le_rfl
      have hF0 : PowerSeries.coeff 1 (Fser q 0) = 1 := by
        unfold Fser
        simp only [tri, Nat.zero_mul, Nat.zero_add, Nat.zero_div, pow_zero, pow_one,
          Aser_zero, map_one, one_mul]
        rw [show PowerSeries.X * (1 + PowerSeries.X) * Bser q 0 =
            PowerSeries.X * ((1 + PowerSeries.X) * Bser q 0) by ring]
        rw [PowerSeries.coeff_succ_X_mul]
        rw [show (1 + PowerSeries.X) * Bser q 0 =
            Bser q 0 + PowerSeries.X * Bser q 0 by ring]
        rw [map_add, PowerSeries.coeff_zero_X_mul, add_zero]
        have g00 : gB (q ^ 3) 0 0 = 1 :=
          RNotesQseries.PartI.Ch03.gaussianBinom_self _ 0
        simp [Bser, beta', g00]
      rw [SF, Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1, add_zero]
      rfl
    · have h := colsum_rec q (Fser q) (Fser_succ q) (coeff_Fser_le q) N
      have hX : PowerSeries.coeff (N + 2)
          ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Fser q 0) = 0 := by
        rw [Fser_zero, PowerSeries.coeff_X]
        simp
      rw [hX, add_zero] at h
      have h' : SF q (N + 1 + 1) = (1 + q ^ (N + 1)) * SF q (N + 1) - SF q N := h
      rw [h', ih (N + 1) (by omega), ih N (by omega)]
      rfl

/-! ## G6. Explicit coefficient. -/

theorem coeff_Fser (q : ℂ) (n N : ℕ) (h : n + 1 ≤ N) :
    PowerSeries.coeff N (Fser q n) = q ^ tri n *
      ∑ r ∈ Finset.range (N - n), alpha82 q n r * beta' q n (N - 1 - n - r) := by
  unfold Fser
  rw [show PowerSeries.C (q ^ tri n) * PowerSeries.X ^ (n + 1) * Aser q n * Bser q n =
      PowerSeries.C (q ^ tri n) * (PowerSeries.X ^ (n + 1) * (Aser q n * Bser q n)) by ring]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [if_pos h]
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrange : (N - (n + 1)).succ = N - n := by omega
  rw [hrange]
  simp only [Aser, Bser, PowerSeries.coeff_mk]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show N - (n + 1) - r = N - 1 - n - r by omega]

/-! ## G7. Row lemma. -/

theorem row_eq (hq : ‖q‖ < 1) (N v : ℕ) (e : ℤ) (hNe : (N:ℤ) - 1 = 3*(v:ℤ) + e)
    (n : ℕ) (hn : n < N) :
    q ^ tri n * ∑ r ∈ Finset.range N,
      (if (e - (n:ℤ) - (r:ℤ)) % 3 = 0 then
        (-1:ℂ) ^ ((e - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
          ch08Gaussian q ((n:ℤ) + 1) r *
          ch08Gaussian (q^3) ((n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0)
    = (-1:ℂ)^v * PowerSeries.coeff N (Fser q n) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (3:ℕ) ≠ 0)
  have hcut : (∑ r ∈ Finset.range N,
      (if (e - (n:ℤ) - (r:ℤ)) % 3 = 0 then
        (-1:ℂ) ^ ((e - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
          ch08Gaussian q ((n:ℤ) + 1) r *
          ch08Gaussian (q^3) ((n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0))
      = ∑ r ∈ Finset.range (N - n),
      (if (e - (n:ℤ) - (r:ℤ)) % 3 = 0 then
        (-1:ℂ) ^ ((e - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
          ch08Gaussian q ((n:ℤ) + 1) r *
          ch08Gaussian (q^3) ((n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0) := by
    rw [← Finset.sum_subset (s₁ := Finset.range (N - n)) (s₂ := Finset.range N)
      (Finset.range_subset_range.mpr (by omega))]
    intro x hxN hxnot
    simp only [Finset.mem_range] at hxN hxnot
    have hxge : N - n ≤ x := by omega
    by_cases hdiv : (e - (n:ℤ) - (x:ℤ)) % 3 = 0
    · rw [if_pos hdiv]
      have ht : ((N:ℤ) - 1 - (n:ℤ) - (x:ℤ)) ≤ -1 := by omega
      have hq' : ((N:ℤ) - 1 - (n:ℤ) - (x:ℤ)) / 3 ≤ -1 := by omega
      have hu : (n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (x:ℤ)) / 3 < (n:ℤ) := by omega
      rw [ch08Gaussian_neg (q^3) _ n hu]
      simp
    · rw [if_neg hdiv]
  rw [hcut]
  have hcell : ∀ r ∈ Finset.range (N - n),
      (if (e - (n:ℤ) - (r:ℤ)) % 3 = 0 then
        (-1:ℂ) ^ ((e - (n:ℤ) - (r:ℤ))/3) * q ^ btri r *
          ch08Gaussian q ((n:ℤ) + 1) r *
          ch08Gaussian (q^3) ((n:ℤ) + ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ))/3) n else 0)
      = (-1:ℂ)^v * alpha82 q n r * beta' q n (N - 1 - n - r) := by
    intro r hr
    have hr' : r < N - n := Finset.mem_range.mp hr
    set t : ℕ := N - 1 - n - r with htdef
    have hnr : n + r + 1 ≤ N := by omega
    have htcast : (t : ℤ) = (N:ℤ) - 1 - (n:ℤ) - (r:ℤ) := by omega
    have heq : e - (n:ℤ) - (r:ℤ) = (t:ℤ) - 3*(v:ℤ) := by omega
    have hmod : (e - (n:ℤ) - (r:ℤ)) % 3 = (t:ℤ) % 3 := by omega
    by_cases hdiv : (e - (n:ℤ) - (r:ℤ)) % 3 = 0
    · have htmod : (t:ℤ) % 3 = 0 := by omega
      have htn : t % 3 = 0 := by omega
      have hdiv' : (e - (n:ℤ) - (r:ℤ)) / 3 = (t / 3 : ℤ) - (v:ℤ) := by omega
      have hdiv'' : ((N:ℤ) - 1 - (n:ℤ) - (r:ℤ)) / 3 = (t / 3 : ℤ) := by omega
      rw [if_pos hdiv, hdiv', hdiv'']
      have hn1 : (n:ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      have hnats : (n:ℤ) + (t / 3 : ℤ) = ((n + t / 3 : ℕ) : ℤ) := by push_cast; ring
      rw [hn1, hnats, ch08Gaussian_eq_gB hq (n+1) r, ch08Gaussian_eq_gB hq3 (n + t/3) n]
      have hsym : gB (q^3) (n + t/3) n = gB (q^3) (n + t/3) (t/3) := by
        have h := RNotes.Upstream.gaussianBinomial_symm (q^3) (n + t/3) n (by omega)
        rw [show n + t/3 - n = t/3 by omega] at h
        exact h
      have hinv : ((-1:ℂ)^v)⁻¹ = (-1:ℂ)^v := by
        apply inv_eq_of_mul_eq_one_right
        rw [← mul_pow]
        norm_num
      have hneg : (-1:ℂ) ^ ((t / 3 : ℤ) - (v:ℤ)) = (-1:ℂ)^(t/3) * (-1:ℂ)^v := by
        have h1 : (t / 3 : ℤ) - (v:ℤ) = ((t / 3 : ℕ) : ℤ) - ((v : ℕ) : ℤ) := by omega
        rw [h1, zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0), zpow_natCast, zpow_natCast,
          div_eq_mul_inv, hinv]
      rw [hneg, hsym]
      simp only [alpha82, beta', htn, ↓reduceIte]
      ring
    · have htmod : ¬ (t % 3 = 0) := by omega
      rw [if_neg hdiv]
      simp [beta', htmod]
  rw [Finset.sum_congr rfl hcell]
  have hsum2 : (∑ x ∈ Finset.range (N - n), (-1:ℂ)^v * alpha82 q n x * beta' q n (N - 1 - n - x))
      = (-1:ℂ)^v * ∑ x ∈ Finset.range (N - n), alpha82 q n x * beta' q n (N - 1 - n - x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsum2, coeff_Fser q n N (by omega)]
  ring

/-! ## G8. The denominator column sums. -/

/-- `coeff m (Phi82 q n) = 0` for `m ≤ n`. -/
theorem coeff_Phi82_le (q : ℂ) (n m : ℕ) (h : m ≤ n) :
    PowerSeries.coeff m (Phi82 q n) = 0 := by
  unfold Phi82
  rw [sub_mul, one_mul, map_sub]
  rw [coeff_Fser_le q n m h]
  have h2 : PowerSeries.coeff m (PowerSeries.C (q ^ n) * PowerSeries.X * Fser q n) = 0 := by
    rw [show PowerSeries.C (q ^ n) * PowerSeries.X * Fser q n =
        PowerSeries.C (q ^ n) * (PowerSeries.X ^ 1 * Fser q n) by ring]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hm : 1 ≤ m
    · rw [if_pos hm]
      have : m - 1 ≤ n := by omega
      rw [coeff_Fser_le q n (m - 1) this]
      simp
    · rw [if_neg hm]
      simp
  rw [h2, sub_self]

/-- `Phi82 q 0 = X * ((1 - X^2) * Bser q 0)`. -/
theorem Phi82_zero_form (q : ℂ) :
    Phi82 q 0 = PowerSeries.X * ((1 - PowerSeries.X ^ 2) * Bser q 0) := by
  unfold Phi82 Fser
  simp only [tri, Nat.zero_mul, Nat.zero_add, Nat.zero_div, pow_zero, pow_one,
    Aser_zero, map_one, one_mul]
  ring

/-- `S_Φ N = (ch08PQ0 q N).2` for `N ≥ 1`. -/
theorem SPhi82_eq (q : ℂ) (N : ℕ) (hN : 1 ≤ N) : SPhi82 q N = (ch08PQ0 q N).2 := by
  have hbase1 : SPhi82 q 1 = 1 := by
    have h0 : PowerSeries.coeff 1 (Phi82 q 0) = 1 := by
      rw [Phi82_zero_form, PowerSeries.coeff_succ_X_mul]
      rw [show (1 - PowerSeries.X ^ 2) * Bser q 0 =
          Bser q 0 - PowerSeries.X ^ 2 * Bser q 0 by ring]
      rw [map_sub, PowerSeries.coeff_X_pow_mul']
      rw [if_neg (by omega : ¬ 2 ≤ 0)]
      have g00 : gB (q ^ 3) 0 0 = 1 :=
        RNotesQseries.PartI.Ch03.gaussianBinom_self _ 0
      simp [Bser, beta', g00]
    have h1 : PowerSeries.coeff 1 (Phi82 q 1) = 0 := coeff_Phi82_le q 1 1 le_rfl
    rw [SPhi82, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, add_zero]
  have hbase0 : SPhi82 q 0 = 0 := by
    rw [SPhi82]
    simp [Phi82, Fser, Aser, Bser, alpha82, beta', tri, btri]
  have hbase2 : SPhi82 q 2 = q := by
    have hrec := colsum_rec q (Phi82 q) (Phi82_succ q) (coeff_Phi82_le q) 0
    have hX : PowerSeries.coeff 2 ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Phi82 q 0) = -1 := by
      rw [Phi82_zero]
      rw [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      norm_num
    rw [hX] at hrec
    have h' : SPhi82 q 2 = (1 + q) * SPhi82 q 1 - SPhi82 q 0 - 1 := by
      simpa [SPhi82, sub_eq_add_neg] using hrec
    rw [h', hbase1, hbase0]
    simp
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | _ | _ | N
    · omega
    · simpa [ch08PQ0] using hbase1
    · simpa [ch08PQ0] using hbase2
    · have hrec := colsum_rec q (Phi82 q) (Phi82_succ q) (coeff_Phi82_le q) (N+1)
      have hX : PowerSeries.coeff ((N+1) + 2)
          ((1 - PowerSeries.X + PowerSeries.X ^ 2) * Phi82 q 0) = 0 := by
        rw [Phi82_zero]
        rw [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        rw [if_neg (by omega : ¬ (N+1) + 2 = 1), if_neg (by omega : ¬ (N+1) + 2 = 2)]
        simp
      rw [hX, add_zero] at hrec
      change SPhi82 q (N + 3) = (1 + q ^ (N + 2)) * SPhi82 q (N + 2) - SPhi82 q (N + 1) at hrec
      rw [hrec, ih (N + 2) (by omega) (by omega), ih (N + 1) (by omega) (by omega)]
      rfl

end
end RamanujanLostNotebook.PartI


