-- Prove2me | Definitions.hex_e4.hex_9a.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_BernoulliNonzero
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_BernoulliNonzero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:57:22.836708+00:00
-- url     : https://prove2.me/theorems/e49a984d-254f-59f6-a623-11f8c059370a
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_BernoulliNonzero
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_BernoulliNonzero` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_BernoulliNonzero of the rnote repository at 10f18208.

/- Source-only candidate. NOT RUN; no elaboration or axiom-audit claim.
Mathlib v4.28.0 pin: 8f9d9cff6bd728b17a24e163c9402775d9e6a365. -/
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

/-- Nonzero Bernoulli denominator for the even weights used in Lemma 18. -/
theorem bernoulli_ne_zero_of_even_ge_three643 {m : ℕ}
    (hm : 3 ≤ m) (hmeven : Even m) : (bernoulli m : ℂ) ≠ 0 := by
  rcases hmeven with ⟨k, hk⟩
  have hmk : m = 2 * k := by omega
  have hk0 : k ≠ 0 := by omega
  intro hB
  have hBk : (bernoulli (2 * k) : ℂ) = 0 := by
    simpa only [hmk] using hB
  have hz0 : riemannZeta (2 * (k : ℂ)) = 0 := by
    rw [riemannZeta_two_mul_nat hk0, hBk]
    simp
  have hre : 1 < (2 * (k : ℂ)).re := by
    norm_cast
    omega
  exact riemannZeta_ne_zero_of_one_lt_re hre hz0

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


