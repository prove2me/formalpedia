-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_15_6_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:59.976801+00:00
-- url     : https://prove2.me/submissions/3bb3aa2f-cbf1-4ba5-896b-5abc15dbe73d

import Definitions.hex_ca.hex_bc.Def_RNotes_PartI_Chapter15_Entry_15_6_1_d2
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c7.hex_dd.Def_RNotes_PartI_Chapter15_Entry_15_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_15_6_1`

Title: Differential equation for lambda.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.6.1, p. 342, eq. (15.6.3).
Follows from: only in part, from `RNotes.PartI.Chapter15.Entry_15_6_1.w_hasDerivAt`. Entry_15_6_1 proves (privately) `w_hasDerivAt : HasDerivAt w (w t * S t * f (t^5)^5 / f t) t` for w t = t f(t^5)^6/f(t)^6 = lambda and S = u^5 + u^-5, plus private `sqrt_rad`/`H_eq` relating sqrt(125 w + 22 + 1/w) to sqrt t f(t^5)^3/f(t)^3 * S. Together these give the node's derivative (lambda sqrt(rad) = sqrt(125 lambda^3 + 22 lambda^2 + lambda)), but no single rnote theorem states
it. Confidence medium.
Difference: The rnote declarations are `private`; the derivative is stated with the factor S = u^5 + u^-5 (u the Rogers-Ramanujan product), not with sqrt(125 λ³ + 22 λ² + λ) and sqrt q F^2 F(q^5)^2 / q; the conversion uses private lemmas `S_sq`, `sqrt_rad`, `H_eq`.
Difference: rnote `w`, `f`, `u` versus platform `ch15Lambda`, `ch15F`, `ch15U`; ch15Lambda is not vendored.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt ch15Lambda
      (Real.sqrt q * ch15F q ^ 2 * ch15F (q ^ 5) ^ 2 *
        Real.sqrt (125 * ch15Lambda q ^ 3 + 22 * ch15Lambda q ^ 2 + ch15Lambda q) / q) q := by
  have hf : ch15F = RNotes.PartI.Chapter15.f := by
    funext x
    unfold ch15F eulerF qPochInf RNotes.PartI.Chapter15.f
    rfl
  have hl : ch15Lambda =
      (fun x : ℝ => x * RNotes.PartI.Chapter15.f (x^5)^6 /
        RNotes.PartI.Chapter15.f x^6) := by
    unfold ch15Lambda
    rw [hf]
  rw [hl, hf]
  exact RNotes.PartI.Chapter15.Entry_15_6_1.lambda_hasDerivAt q ⟨hq0, hq1⟩
