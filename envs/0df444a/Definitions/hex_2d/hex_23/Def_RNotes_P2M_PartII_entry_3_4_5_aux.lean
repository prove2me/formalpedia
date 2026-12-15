-- Prove2me | Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
-- name    : RNotes_P2M_PartII_entry_3_4_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:31.19458+00:00
-- url     : https://prove2.me/theorems/2d23ab40-3701-5470-b454-5fd586f3211e
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_5_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_5_aux of the rnote repository at acdddf1a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_5`.

The node's statement is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_4_5.statement_of_chapterDomain` with the
platform definitions; the translation is by unfolding, plus the summability
of the literal summand from the uniform bounds of Entry 1.4.3.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The platform finite q-Pochhammer symbol is rnote's. -/
lemma qPoch_eq_finiteQPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  rw [qPoch, RNotes.finiteQPoch_eq_prod_range]

private lemma two_mul_thetaForwardInteger' (n : ℤ) :
    2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
  unfold RNotes.thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private lemma two_mul_thetaBackwardInteger' (n : ℤ) :
    2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
  unfold RNotes.thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

/-- The platform `thetaPsi` is rnote's `psi`. -/
lemma thetaPsi_eq_psi (q : ℂ) :
    thetaPsi q = RNotes.PartII.Chapter01.Entry_1_6_6.psi q := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have htri : RNotesQseries.triangular n = n * (n + 1) / 2 := by
    have h := RNotesQseries.two_mul_triangular n
    omega
  rw [htri]

/-- The platform `thetaPhi` is rnote's `f(z,z)`. -/
lemma thetaPhi_eq_ramanujanTheta (z : ℂ) :
    thetaPhi z = RNotes.ramanujanTheta z z := by
  unfold thetaPhi RNotes.ramanujanTheta RNotes.ramanujanThetaTerm
  apply tsum_congr
  intro n
  rw [← pow_add]
  congr 1
  have hsq : (RNotes.thetaForwardExponent n : ℤ) + RNotes.thetaBackwardExponent n = n ^ 2 := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger' n, two_mul_thetaBackwardInteger' n]
  have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    simpa only [pow_two] using (Int.natAbs_mul_self (a := n))
  exact_mod_cast (hn.trans hsq.symm)

/-- Summability of the Entry 3.4.5 summand. -/
lemma term_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^n) := by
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
  exact mul_le_mul
    (mul_le_mul (hC₁ n) (hC₂ (2*n+1)) (norm_nonneg _) hC₁0)
    (le_refl _) (pow_nonneg (norm_nonneg q) n) (mul_nonneg hC₁0 hC₂0)

/-- The Entry 3.4.5 identity. -/
lemma entry_3_4_5_eq (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^n) =
      thetaPsi (-(q^3)) / thetaPhi (-q) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_5.statement_of_chapterDomain hq
  have hterm : (∑' n : ℕ,
      ((qPoch (-q) (q^2) n) / (qPoch q q (2*n+1))) * q^n) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_5.term q n := by
    apply tsum_congr
    intro n
    rw [RNotes.PartII.Chapter03.Entry_3_4_5.term]
    simp [qPoch_eq_finiteQPoch]
  simpa [RNotes.PartII.Chapter03.Entry_3_4_5.statement,
    RNotes.PartII.Chapter03.Entry_3_4_5.leftSeries,
    RNotes.PartII.Chapter03.Entry_3_4_5.psiNeg3,
    RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg,
    hterm, thetaPsi_eq_psi, thetaPhi_eq_ramanujanTheta] using h

end

end RamanujanLostNotebook.PartII


