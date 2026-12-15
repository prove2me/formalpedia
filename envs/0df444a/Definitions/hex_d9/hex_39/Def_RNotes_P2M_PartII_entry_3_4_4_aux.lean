-- Prove2me | Definitions.hex_d9.hex_39.Def_RNotes_P2M_PartII_entry_3_4_4_aux
-- name    : RNotes_P2M_PartII_entry_3_4_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:32:24.511479+00:00
-- url     : https://prove2.me/theorems/d9391d8c-34d6-5a08-b5dc-d6bd89b4482d
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_4_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_4_aux of the rnote repository at acdddf1a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_56.hex_e3.Def_RNotes_PartII_Chapter03_Entry_3_4_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_4`.

The node's statement is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_4_4.statement_of_chapterDomain` with the
platform definitions; the translation is by unfolding, plus the summability
of the literal summand from the uniform bounds of Entry 1.4.3 (the shifted
quadratic weight is bounded by the geometric weight `‖q‖^n`).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the Entry 3.4.4 summand. -/
lemma term_summable_344 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^((n+1)^2)) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) (q^2) hq2
  obtain ⟨C₂, hC₂⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqinf
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have hmajor : Summable (fun n : ℕ => (C₁ * C₂) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C₁ * C₂)
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [qPoch_eq_finiteQPoch (-q) (q^2) n, qPoch_eq_finiteQPoch q q (2*n+1)]
  simp only [div_eq_mul_inv, norm_mul, norm_pow]
  have hpow_le : ‖q‖ ^ ((n+1)^2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  exact mul_le_mul
    (mul_le_mul (hC₁ n) (hC₂ (2*n+1)) (norm_nonneg _) hC₁0)
    hpow_le (pow_nonneg (norm_nonneg q) ((n+1)^2)) (mul_nonneg hC₁0 hC₂0)

/-- The Entry 3.4.4 identity. -/
lemma entry_3_4_4_eq (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^((n+1)^2)) =
      q * thetaPsi (q^6) / thetaPsi (-q) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_4.statement_of_chapterDomain hq
  have hterm : (∑' n : ℕ,
      ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^((n+1)^2)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_4.term q n := by
    apply tsum_congr
    intro n
    rw [RNotes.PartII.Chapter03.Entry_3_4_4.term]
    simp [qPoch_eq_finiteQPoch]
  simpa [RNotes.PartII.Chapter03.Entry_3_4_4.statement,
    RNotes.PartII.Chapter03.Entry_3_4_4.leftSeries,
    hterm, thetaPsi_eq_psi] using h

end

end RamanujanLostNotebook.PartII


