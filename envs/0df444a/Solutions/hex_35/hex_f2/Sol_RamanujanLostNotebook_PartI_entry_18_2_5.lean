-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:11:17.627993+00:00
-- url     : https://prove2.me/submissions/55077c51-2fad-4d7b-b4c0-b0109618532c

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_77.hex_23.Def_RNotes_PartI_Chapter18_Entry_18_2_5
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_5`

Title: Four-triangle Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.5, p. 398, eq. (3.22).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_5.entry_18_2_5`. Theorem entry_18_2_5 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry05` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (4n+2) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series ∑' n : ℕ, q ^ (n * (n + 1) / 2)).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((2 * n + 1 : ℕ) : ℂ) * q ^ (2 * n + 1) / (1 - q ^ (4 * n + 2))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (4 * n + 2)) ≠ 0) ∧
      q * thetaPsi (q ^ 2) ^ 4 = ∑' n : ℕ, s1 n := by
  dsimp only
  let Q : ℂ := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    change ‖q ^ 2‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hden (n : ℕ) : 1 - ‖Q‖ ≤ ‖1 - Q ^ (n + 1)‖ := by
    have hpow : ‖Q‖ ^ (n + 1) ≤ ‖Q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    have h := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
    rw [norm_one, norm_pow] at h
    linarith
  have hpow (n : ℕ) : Q ^ (2 * n + 1) = q ^ (4 * n + 2) := by
    dsimp only [Q]
    rw [← pow_mul]
    congr 1
    omega
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := ‖q‖) (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)).summable
  have hg' : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ n) := by
    simpa only [Nat.choose_one_right] using hg
  have hm : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * ‖q‖ ^ n / (1 - ‖Q‖)) := by
    simpa only [div_eq_mul_inv] using hg'.mul_right (1 - ‖Q‖)⁻¹
  let d : ℕ → ℂ := fun n =>
    ((n + 1 : ℕ) : ℂ) * q ^ n / (1 - Q ^ (n + 1))
  have hd : Summable d := by
    apply hm.of_norm_bounded
    intro n
    dsimp only [d]
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (hden n)
  have he : Summable (fun n : ℕ => d (2 * n)) :=
    hd.comp_injective (fun _ _ h => by omega)
  refine ⟨?_, ?_, ?_⟩
  · refine (he.mul_right q).congr ?_
    intro n
    dsimp only [d]
    rw [hpow n, pow_succ' q (2 * n)]
    ring
  · intro n
    rw [← hpow n]
    exact norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (hden (2 * n)))
  · have h := RNotes.PartI.Chapter18.Entry_18_2_5.entry_18_2_5 q
    unfold RNotes.PartI.Chapter18.entry05 RNotes.PartI.Chapter18.printedDomain at h
    simpa only [thetaPsi, RNotes.PartI.Chapter18.psi] using h hq
