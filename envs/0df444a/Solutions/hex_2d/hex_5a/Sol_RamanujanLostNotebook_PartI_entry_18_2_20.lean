-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_20
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:08:36.477886+00:00
-- url     : https://prove2.me/submissions/9d53e6d9-5b9d-4902-8b2f-8b1a9b5ab72d

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1b.hex_ac.Def_RNotes_PartI_Chapter18_Entry_18_2_20
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_20`

Title: Cubic Euler quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.20, p. 406, eq. (1.41); (3.71).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_20.entry_18_2_20`. Theorem entry_18_2_20 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry20` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator 1 - q ^ (n+1) and 1 - q ^ (3(n+1)) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct eulerF (q ^ 3) ≠ 0; the public theorem `RNotes.eulerPochhammerInfinity_ne_zero` (module RNotes.Foundation.FiniteAnalyticQPochhammer) gives it after unfolding.
Difference: extra conjuncts Multipliable (fun n => 1 - q ^ (n+1)) and the same for q ^ 3; not exported by rnote, standard from summability of ‖q‖ ^ (n+1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. eulerF q = qPochInf q q = ∏' k, (1 - q * q ^ k) and rnote's fMinus q = qPochhammerInfinity q q = ∏' n, qPochhammerFactor q q n = ∏' n, (1 - q * q ^ n): the same product after unfolding.
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry18_2_20_legendre (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  classical
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 3, k ^ 2 % 3 = r) ↔ r = 0 ∨ r = 1 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 3 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  simp only [ch18Legendre, RNotes.PartI.Chapter18.chi3, hsq]
  rcases hcases with h | h | h <;> simp [h]

private theorem entry18_2_20_euler (z : ℂ) :
    eulerF z = RNotes.PartI.Chapter18.fMinus z := by
  unfold eulerF qPochInf RNotes.PartI.Chapter18.fMinus
    RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  rfl

private theorem entry18_2_20_sum (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ =>
      (RNotes.PartI.Chapter18.chi3 (n+1) : ℂ)*z^(n+1)/(1-z^(n+1))) := by
  have hL : Summable (fun k : ℕ => z^k/(1-z^k)) := by
    simpa using
      (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := z) hz)
  have hs : Summable (fun n : ℕ => z^(n+1)/(1-z^(n+1))) :=
    (summable_nat_add_iff 1).mpr hL
  apply hs.norm.of_norm_bounded
  intro n
  rw [mul_div_assoc,norm_mul]
  have hc : ‖(RNotes.PartI.Chapter18.chi3 (n+1) : ℂ)‖ ≤ 1 := by
    unfold RNotes.PartI.Chapter18.chi3
    split_ifs <;> norm_num
  exact mul_le_of_le_one_left (norm_nonneg _) hc

private theorem entry18_2_20_prod (z : ℂ) (hz : ‖z‖ < 1) :
    Multipliable (fun n : ℕ => (1 : ℂ)-z^(n+1)) := by
  have he : (fun n : ℕ => (1 : ℂ)-z^(n+1)) =
      RNotes.qPochhammerFactor z z := by
    funext n
    change 1-z^(n+1) = 1-z*z^n
    rw [pow_succ']
  rw [he]
  exact (RNotes.qPochhammer_converges z z hz).multipliable

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      eulerF (q ^ 3) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 3) ^ (n + 1)) ∧
      eulerF (q) ^ 3 / eulerF (q ^ 3) = 1 - 3 * (∑' n : ℕ, s1 n) + 9 * (∑' n : ℕ, s2 n) := by
  dsimp only
  simp only [entry18_2_20_legendre,entry18_2_20_euler]
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs2 : Summable (fun n : ℕ =>
      (RNotes.PartI.Chapter18.chi3 (n+1) : ℂ)*q^(3*(n+1))/
        (1-q^(3*(n+1)))) := by
    simpa only [pow_mul] using entry18_2_20_sum (q^3) hq3
  have hden (k : ℕ) (hk : k ≠ 0) : 1-q^k ≠ 0 := by
    intro h
    have hp : ‖q^k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq hk
    rw [(sub_eq_zero.mp h).symm,norm_one] at hp
    exact (lt_irrefl 1) hp
  refine ⟨entry18_2_20_sum q hq,hs2,
    fun n => hden (n+1) (by omega),
    fun n => hden (3*(n+1)) (by omega),
    ?_,entry18_2_20_prod q hq,entry18_2_20_prod (q^3) hq3,?_⟩
  · exact RNotes.eulerPochhammerInfinity_ne_zero (q^3) hq3
  · exact RNotes.PartI.Chapter18.Entry_18_2_20.entry_18_2_20 q hq
