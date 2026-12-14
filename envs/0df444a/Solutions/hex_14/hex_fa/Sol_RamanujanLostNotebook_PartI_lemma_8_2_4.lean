-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_8_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:50.129486+00:00
-- url     : https://prove2.me/submissions/68aaa587-7c52-4c0d-87e7-8457aadb18ad

import Definitions.hex_b3.hex_9f.Def_RNotes_P2M_PartI_lemma_8_2_4_aux
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_8_2_4`

Title: Signed numerator limits in three residue classes.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.4, p. 204, eq. (8.2.13).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) :
    Filter.Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08P q 0 (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds ((1 / 3 : ℂ) * (-w) ^ epsilon * (1 - w ^ 2) * (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon + 1)) * qPochInf (w * q) q * qPochInf (q ^ 2) (q ^ 3))) := by
  rcases l824_roots w hw hw1 with h | h
  · subst w
    exact l824_canonical q hq epsilon he
  · subst w
    exact l824_conjugate q hq epsilon he

