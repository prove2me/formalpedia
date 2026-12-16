-- Prove2me | Definitions.hex_e6.hex_fb.Def_RNotes_P2M_PartII_entry_3_5_4_b_aux
-- name    : RNotes_P2M_PartII_entry_3_5_4_b_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:49:25.711091+00:00
-- url     : https://prove2.me/theorems/e6fb3c69-d737-5791-b4f8-9372b2c408bc
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_4_b_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_4_b_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_4_b_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_17.hex_f8.Def_RNotes_P2M_PartII_entry_3_5_4_a_aux
import Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_4_b`.

The node's identity is the composition of the rnote theorems
`RNotes.PartII.Chapter03.Entry_3_5_4.firstStatement_proof` and
`secondStatement_proof`; the summability obligation is inherited from
`entry_3_5_4_a_aux`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The Entry 3.5.4 second identity, from the theta quotient to the product. -/
lemma identity_354b (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1:ℂ)^n * q^(n^2) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) n)) =
      (qPochInf (q^7) (q^7) * ramanujanTheta (-(q^2)) (-(q^5))) /
        (qPochInf (q^2) (q^2) * ramanujanTheta q (q^6)) := by
  have h1 := RNotes.PartII.Chapter03.Entry_3_5_4.firstStatement_proof q hq
  have h2 := RNotes.PartII.Chapter03.Entry_3_5_4.secondStatement_proof q hq
  have hleft : (∑' n : ℕ, (-1:ℂ)^n * q^(n^2) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) n)) =
      RNotes.PartII.Chapter03.Entry_3_5_4.sourceSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * q^(n^2) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) n)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_4.sourceTerm q n
    apply tsum_congr
    intro n
    simp [RNotes.PartII.Chapter03.Entry_3_5_4.sourceTerm, qPoch_eq_finiteQPoch]
  have hright : RNotes.PartII.Chapter03.Entry_3_5_4.productQuotient q =
      (qPochInf (q^7) (q^7) * ramanujanTheta (-(q^2)) (-(q^5))) /
        (qPochInf (q^2) (q^2) * ramanujanTheta q (q^6)) := by
    rw [qPochInf_eq_qPochhammerInfinity]
    rfl
  rw [hleft, ← hright]
  exact h1.trans h2

end

end RamanujanLostNotebook.PartII


