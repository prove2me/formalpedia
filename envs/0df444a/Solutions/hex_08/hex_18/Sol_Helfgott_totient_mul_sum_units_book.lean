-- Prove2me | solution 1 for Helfgott.totient_mul_sum_units_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T08:35:39.641599+00:00
-- url     : https://prove2.me/submissions/a407e581-3bdc-4f51-9acb-aa7a39a73996

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
import Theorems.hex_c5.hex_53.Thm_Helfgott_parseval_chars_book
import Theorems.hex_a2.hex_b0.Thm_Helfgott_sum_char_mul_S_book

open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

theorem solution {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    (q.totient : ℝ) * ∑ b ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        ‖Helfgott.expSum a (((((b.val : ℝ) / (q : ℝ) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 =
      ∑ ψ : DirichletCharacter ℂ q,
        ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ‖Helfgott.Schar ψ⁻¹ a β‖ ^ 2 := by
  classical
  rw [← Helfgott.parseval_chars_book (F := fun b : ZMod q =>
    Helfgott.expSum a (((((b.val : ℝ) / (q : ℝ) + β : ℝ))) : AddCircle (1 : ℝ)))]
  refine Finset.sum_congr rfl (fun ψ _ => ?_)
  rw [Helfgott.sum_char_mul_S_book ψ ha hcop β, norm_mul, mul_pow]
