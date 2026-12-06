-- Prove2me | Definitions.hex_ca.hex_41.Def_RNotes_PartI_Chapter12_Entry_12_3_5
-- name    : RNotes_PartI_Chapter12_Entry_12_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:33.107287+00:00
-- url     : https://prove2.me/theorems/ca4114ee-1302-588d-b9ef-f5271784922e
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_5
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_5 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_97.hex_b6.Def_RNotes_PartI_Chapter12_CubicPF

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.5 (lost notebook p. 39)

Printed page 268, one-based PDF page 271, display (12.3.10).

Verbatim: *For `a ≠ 0`,*
```text
 ∑_{n=0}^{∞} q^{3n^2} / ((-a;q^3)_{n+1} (-q^3/a;q^3)_n)
  - ∑_{n=0}^{∞} q^{3n^2+3n+1} / ((-aq;q^3)_{n+1} (-q^2/a;q^3)_{n+1})
  - (1/a) ∑_{n=0}^{∞} q^{3n^2+3n+1} / ((-q/a;q^3)_{n+1} (-aq^2;q^3)_{n+1})
   = (q)_∞^2 / ((q^3;q^3)_∞ (-a)_∞ (-q/a)_∞).
```
(`(x)_∞ = (x;q)_∞`.)  Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0`,
`-a ∉ {q^k : k ∈ ℤ}` (no denominator vanishes).

Numerical check (mpmath, 40 digits, 3 complex points): residuals `< 4e-40`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_5

open RNotes RNotes.PartI.Chapter12.PF

/-- Domain of (12.3.10). -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)

/-- Entry 12.3.5, (12.3.10). -/
theorem entry_12_3_5 (q a : ℂ) (h : Domain q a) :
    (∑' n : ℕ, q ^ (3 * n ^ 2) /
        (poch (-a) (q ^ 3) (n + 1) * poch (-(q ^ 3 / a)) (q ^ 3) n)) -
      (∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(a * q)) (q ^ 3) (n + 1) * poch (-(q ^ 2 / a)) (q ^ 3) (n + 1))) -
      1 / a * (∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-(q / a)) (q ^ 3) (n + 1) * poch (-(a * q ^ 2)) (q ^ 3) (n + 1))) =
      pinf q q ^ 2 / (pinf (q ^ 3) (q ^ 3) * pinf (-a) q * pinf (-(q / a)) q) := by
  obtain ⟨hq, hq0, ha, horb⟩ := h
  exact CubicPF.literal_cubic q a hq hq0 ha horb

end RNotes.PartI.Chapter12.Entry_12_3_5


