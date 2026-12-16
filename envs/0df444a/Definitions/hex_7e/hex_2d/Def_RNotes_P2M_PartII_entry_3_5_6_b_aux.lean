-- Prove2me | Definitions.hex_7e.hex_2d.Def_RNotes_P2M_PartII_entry_3_5_6_b_aux
-- name    : RNotes_P2M_PartII_entry_3_5_6_b_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:55:01.356515+00:00
-- url     : https://prove2.me/theorems/7e2d00c4-4b20-5a66-b98a-30e0af1cd2f6
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_6_b_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_6_b_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_6_b_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_4f.hex_d8.Def_RNotes_P2M_PartII_entry_3_5_6_a_aux
import Definitions.hex_fe.hex_e5.Def_RNotes_PartII_Chapter03_Entry_3_5_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_6_b`.

The node's identity is the composition of the rnote theorems
`RNotes.PartII.Chapter03.Entry_3_5_6.firstStatement_proof` and
`secondStatement_proof`; the summability obligation is inherited from
`entry_3_5_6_a_aux`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The Entry 3.5.6 second identity, from the theta quotient to the product. -/
lemma identity_356b (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      (qPochInf (q^7) (q^7) * ramanujanTheta (-q) (-(q^6))) /
        (qPochInf (q^2) (q^2) * ramanujanTheta (q^3) (q^4)) := by
  have h1 := RNotes.PartII.Chapter03.Entry_3_5_6.firstStatement_proof q hq
  have h2 := RNotes.PartII.Chapter03.Entry_3_5_6.secondStatement_proof q hq
  have hleft : (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      RNotes.PartII.Chapter03.Entry_3_5_6.sourceSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_6.sourceTerm q n
    apply tsum_congr
    intro n
    simp [RNotes.PartII.Chapter03.Entry_3_5_6.sourceTerm, qPoch_eq_finiteQPoch]
  have hright : RNotes.PartII.Chapter03.Entry_3_5_6.productQuotient q =
      (qPochInf (q^7) (q^7) * ramanujanTheta (-q) (-(q^6))) /
        (qPochInf (q^2) (q^2) * ramanujanTheta (q^3) (q^4)) := by
    rw [qPochInf_eq_qPochhammerInfinity]
    rfl
  rw [hleft, ← hright]
  exact h1.trans h2

end

end RamanujanLostNotebook.PartII


