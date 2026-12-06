-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_2_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:39.149472+00:00
-- url     : https://prove2.me/submissions/224ff893-0e2f-409a-bd04-8049d3b107e9

import Definitions.hex_87.hex_5e.Def_RNotesQseries_Chapter07_d2
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Mathlib
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_2_a`

Title: Rogers–Ramanujan product a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G` (`G q = 1 / (poch q (q^5) * poch (q^4) (q^5))`; also the conjunction `Entry_3_2_2.entry_3_2_2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `rrG` versus rnote `RNotes.PartI.Chapter03.G`; see also `Entry_3_2_2.G_eq_upstream`. Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: the node writes `q ^ 1` where rnote writes `q`.
Difference: extra conjuncts: `Summable` of the series, the product `≠ 0`, two `Multipliable` facts, and `qPoch q q j ≠ 0` for all `j`.
-/
namespace RamanujanLostNotebook.PartI

/-- Identify the platform's finite product with the upstream recursive
symbol, for arbitrary parameters. -/
private theorem p322a_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

/-- The two upstream finite symbols agree on the Euler denominator. -/
private theorem p322a_euler (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  calc
    qPoch q q n = RNotes.Upstream.finiteQPoch q q n :=
      p322a_poch q q n
    _ = RNotes.Upstream.finiteQPochhammer q n :=
      RNotesQseries.qPoch_q_eq_qPochhammer q n

/-- Both infinite-product definitions have the same factor family. -/
private theorem p322a_inf (a b : ℂ) :
    qPochInf a b = RNotes.qPochhammerInfinity a b := by
  rfl

private theorem p322a_G (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p322a_euler, pow_two]

/-- Transfer the actual upstream summability theorem, not just the
totalized value of its infinite sum. -/
private theorem p322a_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n) := by
  have he : (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n) =
      RNotesQseries.PartII.Ch07.rrJTerm 1 q := by
    funext n
    rw [RNotesQseries.PartII.Ch07.rrJTerm_eq,
      p322a_euler, pow_two, one_pow, one_mul]
  rw [he]
  exact RNotesQseries.PartII.Ch07.summable_rrJTerm 1 q hq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 1)) (q ^ 5)) * ((qPochInf (q ^ 4)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrG q = 1 / (qPochInf (q ^ 1) (q ^ 5) * qPochInf (q ^ 4) (q ^ 5))) := by
  have h1 : ‖q ^ 1‖ < 1 := by
    simpa only [pow_one] using hq
  have h4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hp1 : qPochInf (q ^ 1) (q ^ 5) ≠ 0 := by
    rw [p322a_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 1) (q ^ 5) h1 h5
  have hp4 : qPochInf (q ^ 4) (q ^ 5) ≠ 0 := by
    rw [p322a_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 4) (q ^ 5) h4 h5
  have hm1 : Multipliable (fun k : ℕ => 1 - (q ^ 1) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 1) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 1) (q ^ 5) h5).multipliable
  have hm4 : Multipliable (fun k : ℕ => 1 - (q ^ 4) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 4) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 4) (q ^ 5) h5).multipliable
  have hden : ∀ j : ℕ, qPoch q q j ≠ 0 := by
    intro j
    rw [p322a_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq j
  refine ⟨p322a_summable q hq, mul_ne_zero hp1 hp4, hm1, hm4, hden, ?_⟩
  rw [p322a_G, p322a_inf (q ^ 1) (q ^ 5),
    p322a_inf (q ^ 4) (q ^ 5), pow_one]
  exact RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G q hq
