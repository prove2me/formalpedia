-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:40.412938+00:00
-- url     : https://prove2.me/submissions/51c099d6-d180-47ce-9b96-da0e95ac7709

import Definitions.hex_87.hex_5e.Def_RNotesQseries_Chapter07_d2
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Mathlib
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_2_b`

Title: Rogers–Ramanujan product b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.2, p. 87.
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H` (`H q = 1 / (poch (q^2) (q^5) * poch (q^3) (q^5))`; also `Entry_3_2_2.entry_3_2_2`); statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `rrH` uses `q ^ (n ^ 2 + n)`, rnote `RNotes.PartI.Chapter03.H` uses `q ^ (n * (n + 1))`; see also `Entry_3_2_2.H_eq_upstream`. Difference: platform series use `q ^ (n ^ 2)` and `qPoch` while rnote uses `q ^ (n * n)` and `RNotes.Upstream.finiteQPochhammer`/`finiteQPoch` (upstream library abbreviations; agreement unchecked); `qPochInf` versus rnote `poch = RNotes.qPochhammerInfinity` (same product `∏' (1 - a * q ^ k)`).
Difference: extra conjuncts: `Summable` of the series, the product `≠ 0`, two `Multipliable` facts, and `qPoch q q j ≠ 0` for all `j`.
-/
namespace RamanujanLostNotebook.PartI

/-- Align the platform finite product with the recursive upstream symbol. -/
private theorem p322b_poch (a b : ℂ) (n : ℕ) :
    qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
  exact (RNotes.finiteQPoch_eq_prod_range a b n).symm

private theorem p322b_euler (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  calc
    qPoch q q n = RNotes.Upstream.finiteQPoch q q n :=
      p322b_poch q q n
    _ = RNotes.Upstream.finiteQPochhammer q n :=
      RNotesQseries.qPoch_q_eq_qPochhammer q n

private theorem p322b_inf (a b : ℂ) :
    qPochInf a b = RNotes.qPochhammerInfinity a b := by
  rfl

/-- The exponent n^2+n equals n(n+1), including at n=0. -/
private theorem p322b_H (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  have he : n ^ 2 + n = n * (n + 1) := by ring
  rw [p322b_euler, he]

/-- The platform summand is literally the summand of J(q,q). -/
private theorem p322b_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n) := by
  have he : (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n) =
      RNotesQseries.PartII.Ch07.rrJTerm q q := by
    funext n
    have hn : n ^ 2 + n = n + n * n := by ring
    rw [RNotesQseries.PartII.Ch07.rrJTerm_eq,
      p322b_euler, hn, pow_add]
  rw [he]
  exact RNotesQseries.PartII.Ch07.summable_rrJTerm q q hq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n)) ∧
    ((((qPochInf (q ^ 2)) (q ^ 5)) * ((qPochInf (q ^ 3)) (q ^ 5))) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k)) ∧
    (∀ j : ℕ, qPoch q q j ≠ 0) ∧
    (rrH q = 1 / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hp2 : qPochInf (q ^ 2) (q ^ 5) ≠ 0 := by
    rw [p322b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 5) h2 h5
  have hp3 : qPochInf (q ^ 3) (q ^ 5) ≠ 0 := by
    rw [p322b_inf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 3) (q ^ 5) h3 h5
  have hm2 : Multipliable (fun k : ℕ => 1 - (q ^ 2) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 2) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 2) (q ^ 5) h5).multipliable
  have hm3 : Multipliable (fun k : ℕ => 1 - (q ^ 3) * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 3) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 3) (q ^ 5) h5).multipliable
  have hden : ∀ j : ℕ, qPoch q q j ≠ 0 := by
    intro j
    rw [p322b_poch]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq j
  refine ⟨p322b_summable q hq, mul_ne_zero hp2 hp3, hm2, hm3, hden, ?_⟩
  rw [p322b_H, p322b_inf (q ^ 2) (q ^ 5),
    p322b_inf (q ^ 3) (q ^ 5)]
  exact RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H q hq
