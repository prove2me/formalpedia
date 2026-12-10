-- Prove2me | Definitions.hex_ff.hex_17.Def_RNotes_P2M_PartI_entry_9_3_5
-- name    : RNotes_P2M_PartI_entry_9_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:50:30.748105+00:00
-- url     : https://prove2.me/theorems/ff17c248-acd0-56a5-9e21-bd41a151570c
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_5
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_5 of the rnote repository at 2f844f7d.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_3_5`

Title: Parameter series with moving product argument.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.3.5, p. 230, eq. (9.3.11).
Follows from: the finite q-binomial expansion of `(−a q^(n+1); q)_n` and the antidiagonal
double sum `Σ_{k,m} a^k q^(3k(k+1)/2) q^(m(k+1)) / ((q;q)_k (q;q)_m)`
(proved in `entry_9_3_5_aux`).
-/
namespace RamanujanLostNotebook.PartI
theorem entry_9_3_5 (q : ℂ) (a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) ∧
    Summable (fun n : ℕ => ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) ∧
    Multipliable (fun k : ℕ => 1 - q * q ^ k) ∧
    (∑' n : ℕ, (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n))) = ((∑' n : ℕ, ((a ^ n) * (q ^ (((3 * n) * (n + 1)) / 2)))) / (qPochInf q q)) := by
  have hK := e935K_summable q a hq
  have hL := e935_LHS_summable q a hq
  have hR := e935_RHS_summable q a hq
  have hm : Multipliable (fun k : ℕ => 1 - q * q^k) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  refine ⟨hL, hR, hm, ?_⟩
  calc
    (∑' n : ℕ, (((qPoch ((-a) * (q ^ (n + 1))) q n) * (q ^ n)) / (qPoch q q n)))
        = ∑' p : ℕ × ℕ, e935K q a p.1 p.2 := by
          rw [RNotes.PartII.Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal
            (fun p : ℕ × ℕ => e935K q a p.1 p.2) hK]
          exact tsum_congr (e935_antidiagonal q a hq)
    _ = ∑' k : ℕ, ∑' m : ℕ, e935K q a k m := Summable.tsum_prod hK
    _ = ∑' k : ℕ, a^k * q^(3*k*(k+1)/2) / qPochInf q q :=
          tsum_congr (e935_row q a hq)
    _ = (∑' k : ℕ, a^k * q^(3*k*(k+1)/2)) / qPochInf q q := tsum_div_const
end RamanujanLostNotebook.PartI


