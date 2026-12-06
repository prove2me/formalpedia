-- Prove2me | Definitions.hex_33.hex_3c.Def_RNotes_PartIII_Chapter06_Entry_6_3_1
-- name    : RNotes_PartIII_Chapter06_Entry_6_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:32.060879+00:00
-- url     : https://prove2.me/theorems/333ce8f9-7a51-5ef1-87e6-5a9cab6acced
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_3_1
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_3_1 of the rnote repository at 10f18208.

import Mathlib
import Definitions.hex_d5.hex_72.Def_RNotesQseries_Pending_Chapter17_Ramanujan7

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part III, Chapter 06, Entry 6.3.1

Ramanujan's mod 7 partition congruence.

The generating-function identity is

  ∑ n≥0 p(7n+5) q^n
    = 7 (q⁷;q⁷)∞³/(q;q)∞⁴
      + 49 q (q⁷;q⁷)∞⁷/(q;q)∞⁸

for |q| < 1.

The second theorem records the coefficient consequence:

  p(7n+5) ≡ 0 (mod 7).
-/

namespace RNotes.PartIII.Chapter06.Entry_6_3_1

open scoped BigOperators

/-- The partition function used throughout Part III.

This is the ordinary integer partition function, not the number-theoretic
prime-counting notation.
-/
def partition (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Infinite q-Pochhammer symbol.

The concrete implementation is shared with the PartIII q-series library.
-/
noncomputable def qPochhammerInf (a q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - a * q ^ n)

/-- The LHS generating function for the 7-dissection.
-/
noncomputable def modSevenPartitionSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, (partition (7 * n + 5) : ℂ) * q ^ n

/-- RHS first term:

    7 (q⁷;q⁷)∞³/(q;q)∞⁴
-/
noncomputable def modSevenRHS₁ (q : ℂ) : ℂ :=
  7 * (qPochhammerInf (q ^ 7) (q ^ 7)) ^ 3 /
    (qPochhammerInf q q) ^ 4

/-- RHS second term:

    49 q (q⁷;q⁷)∞⁷/(q;q)∞⁸
-/
noncomputable def modSevenRHS₂ (q : ℂ) : ℂ :=
  49 * q * (qPochhammerInf (q ^ 7) (q ^ 7)) ^ 7 /
    (qPochhammerInf q q) ^ 8

/-! The theorem `entry_6_3_1_formula` (Σ p(7n+5) qⁿ = modSevenRHS₁ + modSevenRHS₂ for
‖q‖ < 1) lives in `Entry_6_3_1_Final.lean`, same namespace, statement unchanged: its proof
imports files that import this one. Moved by the master 2026-09-26. -/

/-- Coefficient form of Ramanujan's congruence.

The proof extracts the coefficient of `q^n` from the generating-function
identity and uses divisibility of the RHS coefficients by 7.
-/
theorem partition_mod_seven
    (n : ℕ) :
    partition (7 * n + 5) % 7 = 0 := by
  -- Use the proven theorem from qseries_formalization
  have h := RNotesQseries.Pending.Ch17p7.ramanujan_7_dvd_p_7n_plus_5 n
  rw [partition]
  rw [Nat.dvd_iff_mod_eq_zero] at h
  exact h

end RNotes.PartIII.Chapter06.Entry_6_3_1


