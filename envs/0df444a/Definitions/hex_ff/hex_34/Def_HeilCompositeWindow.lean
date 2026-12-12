-- Prove2me | Definitions.hex_ff.hex_34.Def_HeilCompositeWindow
-- name    : HeilCompositeWindow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:31:30.119814+00:00
-- url     : https://prove2.me/theorems/ff341abf-a800-52a0-a0d7-d994d10299a5
-- title:
--   Heilbronn Giraudin module CompositeWindow
-- statement:
--   Module `CompositeWindow` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/CompositeWindow.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Heilbronn.CompositeWindow

/-- Obstruction for the composite modulus `r * B^m`, not `B^(m+1)`.
The high part need not itself be small. -/
theorem exclude {r s low high t : ℤ} (hs : 0 < s) (hlow : 2 * |low| < s)
    (hhigh : ¬ r ∣ high) (ht : t ≡ low + s * high [ZMOD r * s]) : s < 2 * |t| := by
  rw [Int.modEq_iff_dvd] at ht
  obtain ⟨a, ha⟩ := ht
  have hnz : high - r * a ≠ 0 := by
    intro he
    exact hhigh ⟨a, sub_eq_zero.mp he⟩
  have he : t - low = s * (high - r * a) := by linear_combination -ha
  have hb : s ≤ |t - low| := by
    rw [he, abs_mul, abs_of_pos hs]
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs hnz) hs.le
  have habs : |t - low| ≤ |t| + |low| := by
    simpa [sub_eq_add_neg] using abs_add_le t (-low)
  omega

open Finset

/-- Geometric estimate for the entire part strictly below the designated coefficient. -/
theorem low_bound (B A : ℤ) (m : ℕ) (γ : ℕ → ℤ) (hB : 0 < B)
    (hbase : 2 * A ≤ B - 1) (hγ : ∀ j < m, |γ j| ≤ A) :
    2 * |∑ j ∈ range m, γ j * B ^ j| ≤ B ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have hb := ih (fun j hj => hγ j (Nat.lt_succ_of_lt hj))
    have hh := abs_add_le (∑ j ∈ range m, γ j * B ^ j) (γ m * B ^ m)
    rw [abs_mul, abs_of_pos (pow_pos hB m)] at hh
    have htop : 2 * (|γ m| * B ^ m) ≤ (B - 1) * B ^ m := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hγ m (Nat.lt_succ_self m)]) (by positivity)
    linarith only [hb, hh, htop, show (B - 1) * B ^ m = B ^ m * B - B ^ m by ring]

/-- A finite determinant coefficient sequence gives the exclusion window as soon as
its designated coefficient is nonzero mod `r` and lower coefficients are bounded. -/
theorem exclude_of_coefficients (B r A : ℤ) (m extra : ℕ) (γ : ℕ → ℤ)
    (hB : 0 < B) (hrB : r ∣ B) (hbase : 2 * A ≤ B - 1)
    (hγ : ∀ j < m, |γ j| ≤ A) (hmain : ¬ r ∣ γ m)
    (t : ℤ) (ht : t ≡ (∑ j ∈ range (m + (extra + 1)), γ j * B ^ j) [ZMOD r * B ^ m]) :
    B ^ m < 2 * |t| := by
  rw [sum_range_add] at ht
  have he : (∑ j ∈ range (extra + 1), γ (m + j) * B ^ (m + j)) =
      B ^ m * (∑ j ∈ range (extra + 1), γ (m + j) * B ^ j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  rw [he] at ht
  apply exclude (pow_pos hB m) (by linarith [low_bound B A m γ hB hbase hγ]) _ ht
  rw [sum_range_succ', Nat.add_zero, pow_zero, mul_one]
  have hd : r ∣ ∑ j ∈ range extra, γ (m + (j + 1)) * B ^ (j + 1) := by
    apply dvd_sum
    intro j _
    rw [pow_succ]
    exact dvd_mul_of_dvd_right hrB _ |>.mul_left _
  intro h
  apply hmain
  simpa using dvd_sub h hd

/-- The source's first composite-modulus size condition follows directly from
its choice `Q = 600 k^2 r^2 M`, `B = r B₂`, and `B₂ > Q`. This is the
integer inequality `B - 1 ≥ 100 A₀`, with `A₀ = 6 k^2 r^3 M`, needed by the
coefficient-window obstruction. -/
theorem giraudin_base_bound {k r M B₂ B : ℤ} (hr : 0 < r)
    (hQ : 600 * k^2 * r^2 * M < B₂) (hB : r * B₂ = B) :
    100 * (6 * k^2 * r^3 * M) ≤ B - 1 := by
  have hscaled : r * (600 * k^2 * r^2 * M) < r * B₂ :=
    mul_lt_mul_of_pos_left hQ hr
  rw [hB] at hscaled
  nlinarith [hscaled]

/-- The paper's second basic parameter bound, proved with its exact constants:
`B₂ r / M² ≤ 1/2` when `B₂ ≤ 2Q` and `M = 4800 k² r³`. -/
theorem giraudin_theta_bound {k r M B₂ : ℤ} (hr : 0 < r)
    (hM : M = 4800 * k^2 * r^3)
    (hB₂ : B₂ ≤ 1200 * k^2 * r^2 * M) :
    2 * B₂ * r ≤ M^2 := by
  have hscaled : 2 * B₂ * r ≤ 2400 * k^2 * r^3 * M := by
    have hmul := mul_le_mul_of_nonneg_right hB₂ hr.le
    nlinarith [hmul]
  rw [hM] at hscaled ⊢
  nlinarith [hscaled, sq_nonneg (k^2 * r^3)]

end Heilbronn.CompositeWindow

#print axioms Heilbronn.CompositeWindow.exclude_of_coefficients
#print axioms Heilbronn.CompositeWindow.giraudin_base_bound
#print axioms Heilbronn.CompositeWindow.giraudin_theta_bound


