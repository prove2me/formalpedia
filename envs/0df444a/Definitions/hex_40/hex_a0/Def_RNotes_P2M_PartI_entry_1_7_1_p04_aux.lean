-- Prove2me | Definitions.hex_40.hex_a0.Def_RNotes_P2M_PartI_entry_1_7_1_p04_aux
-- name    : RNotes_P2M_PartI_entry_1_7_1_p04_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T06:33:44.39581+00:00
-- url     : https://prove2.me/theorems/40a0c870-50f4-5157-ad78-14baa7306dc1
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p04_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p04_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p04_aux of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.7.1 (iv)

Route: `.goedel/route-1_7_1_p345.md`.
Lemmas 26-30; the node file `entry_1_7_1_p04.lean` proves Lemma 31.
-/
namespace RamanujanLostNotebook.PartI

/-- Lemma 26: equation (v) under `q -> -q`. -/
theorem p71_cross_v_neg (q : ℂ) (hq : ‖q‖ < 1) :
    (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) *
      (RNotes.qPochhammerInfinity (-q) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) *
        RNotes.qPochhammerInfinity (-q ^ 9) (q ^ 10))
    = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_cross_v (-q) (by rwa [norm_neg])
  simpa only [sub_eq_add_neg, neg_mul,
    show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 10 = q ^ 10 by ring,
    show (-q) ^ 1 = -q by ring, show -((-q) ^ 3) = q ^ 3 by ring,
    show -((-q) ^ 7) = q ^ 7 by ring, show (-q) ^ 9 = -q ^ 9 by ring] using h

/-- Lemma 27: Jacobi product for `F(q^4,q^6)`. -/
theorem p71_jtp_4_6 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (q ^ 4) (q ^ 6) =
      RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ 6)) (q ^ 10) *
          RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) := by
  have h := p71_jtpPos q hq0 hq 4 6 (by norm_num)
  simpa [Nat.reduceAdd] using h

/-- Lemma 29: minus product ledger. -/
theorem p71_product_minus (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    RNotes.ramanujanTheta (q ^ 4) (q ^ 6) *
      (RNotes.qPochhammerInfinity (q ^ 1) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 5)) *
      (RNotes.qPochhammerInfinity (-q) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 10) *
        RNotes.qPochhammerInfinity (q ^ 7) (q ^ 10) *
        RNotes.qPochhammerInfinity (-q ^ 9) (q ^ 10))
    = RNotes.qPochhammerInfinity (q ^ 10) (q ^ 10) *
      (RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5)) := by
  have hQ1 : RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 1 10 (by norm_num) (by norm_num)
  have hQ4 : RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 4 10 (by norm_num) (by norm_num)
  have hQ6 : RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 6 10 (by norm_num) (by norm_num)
  have hQ9 : RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10) ≠ 0 :=
    p71_qPoch_ne q hq0 hq 9 10 (by norm_num) (by norm_num)
  have hQ1' : RNotes.qPochhammerInfinity q (q ^ 10) ≠ 0 := by
    simpa [pow_one] using hQ1
  have hN1 : RNotes.qPochhammerInfinity (-q) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 1) (q ^ 10) := by
    rw [eq_div_iff hQ1, mul_comm]
    simpa [pow_one] using p71_sign_plus q hq 1
  have hN4 : RNotes.qPochhammerInfinity (-(q ^ 4)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 4) (q ^ 10) := by
    rw [eq_div_iff hQ4, mul_comm]
    exact p71_sign_plus q hq 4
  have hN6 : RNotes.qPochhammerInfinity (-(q ^ 6)) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) := by
    rw [eq_div_iff hQ6, mul_comm]
    exact p71_sign_plus q hq 6
  have hN9 : RNotes.qPochhammerInfinity (-q ^ 9) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 18) (q ^ 20) /
        RNotes.qPochhammerInfinity (q ^ 9) (q ^ 10) := by
    rw [eq_div_iff hQ9, mul_comm]
    exact p71_sign_plus q hq 9
  have hQ2 : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) := by
    simpa using p71_split10 q hq 2
  have hQ8 : RNotes.qPochhammerInfinity (q ^ 8) (q ^ 10) =
      RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) *
        RNotes.qPochhammerInfinity (q ^ 18) (q ^ 20) := by
    simpa using p71_split10 q hq 8
  rw [p71_jtp_4_6 q hq0 hq]
  rw [p71_split5 q hq 1, p71_split5 q hq 4, p71_split5 q hq 2, p71_split5 q hq 3]
  rw [hN1, hN4, hN6, hN9, hQ2, hQ8]
  field_simp [hQ1, hQ1', hQ4, hQ6, hQ9]

end RamanujanLostNotebook.PartI


