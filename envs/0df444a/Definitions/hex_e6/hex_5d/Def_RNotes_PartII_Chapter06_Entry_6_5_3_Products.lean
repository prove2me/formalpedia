-- Prove2me | Definitions.hex_e6.hex_5d.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Products
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Products
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:49:52.760664+00:00
-- url     : https://prove2.me/theorems/e65d1c95-65eb-5b93-9202-dbc8a6528b29
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Products
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Products` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Products of the rnote repository at ff7e780a.

import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Euler product normalization for Entry 6.5.3

The odd/even dissection and sign pairing cancel only the nonzero even Euler
product. This is the normalization used on printed p.141 / PDF149.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_3_Products
open RNotes

/-- The odd Euler product is the reciprocal negative Euler product on the entire disk. -/
theorem odd_eq_one_div_negative (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q^2) = 1/qPochhammerInfinity (-q) q := by
  have hp := qPochhammerInfinity_even_odd q q hq
  have hs := qPochhammerInfinity_mul_neg q q hq
  have h2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  have hz := eulerPochhammerInfinity_ne_zero (q^2) h2
  have hn := qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
    (finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)
  have hp' : qPochhammerInfinity q q = qPochhammerInfinity q (q^2)*
      qPochhammerInfinity (q^2) (q^2) := by simpa [pow_two] using hp
  have hs' : qPochhammerInfinity q q*qPochhammerInfinity (-q) q =
      qPochhammerInfinity (q^2) (q^2) := by convert hs using 1 <;> (try rfl)
  apply (eq_div_iff hn).mpr
  apply mul_right_cancel₀ hz
  rw [one_mul]
  calc
    _ = (qPochhammerInfinity q (q^2)*qPochhammerInfinity (q^2) (q^2))*
      qPochhammerInfinity (-q) q := by ring
    _ = _ := by rw [← hp',hs']

end RNotes.PartII.Chapter06.Entry_6_5_3_Products


