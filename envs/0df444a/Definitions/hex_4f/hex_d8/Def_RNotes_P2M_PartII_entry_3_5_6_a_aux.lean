-- Prove2me | Definitions.hex_4f.hex_d8.Def_RNotes_P2M_PartII_entry_3_5_6_a_aux
-- name    : RNotes_P2M_PartII_entry_3_5_6_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:53:27.046515+00:00
-- url     : https://prove2.me/theorems/4fd82f8e-8beb-55d8-8aef-515a5a817db6
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_6_a_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_6_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_6_a_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_fe.hex_e5.Def_RNotes_PartII_Chapter03_Entry_3_5_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_6_a`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_5_6.firstStatement_proof`.  The summability
obligation is direct: the two finite q-Pochhammer factors in the denominator
have uniformly bounded inverses on the disk, and the numerator has quadratic
exponential decay.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the source series. -/
lemma source_summable_356 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1:ℂ)^n * q^(n^2+2*n) /
      (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqneg : ‖-q‖ < 1 := by simpa using hq
  have hinf1 : RNotes.qPochhammerInfinity (q^4) (q^4) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^4) hq4 hq4
  have hinf2 : RNotes.qPochhammerInfinity (-q) (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q^2) hqneg hq2
  obtain ⟨C1, hC1⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q^4) (q^4) hq4 hinf1
  obtain ⟨C2, hC2⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-q) (q^2) hq2 hinf2
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have hgeom : Summable (fun n : ℕ => ‖q‖^(n^2)) := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded ?_
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) _)]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  have hmajor : Summable (fun n : ℕ => C1 * C2 * ‖q‖^(n^2)) :=
    hgeom.mul_left (C1 * C2)
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_mul]
  have hsign : ‖(-1:ℂ)^n‖ = 1 := by simp
  rw [hsign, one_mul, norm_pow]
  have hden : ‖(qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))⁻¹‖ ≤ C1 * C2 := by
    rw [mul_inv, norm_mul]
    have h1 : ‖(qPoch (q^4) (q^4) n)⁻¹‖ ≤ C1 := by
      rw [qPoch_eq_finiteQPoch]
      exact hC1 n
    have h2 : ‖(qPoch (-q) (q^2) (n+1))⁻¹‖ ≤ C2 := by
      rw [qPoch_eq_finiteQPoch]
      exact hC2 (n+1)
    exact mul_le_mul h1 h2 (norm_nonneg _) hC10
  have hqpow : ‖q‖ ^ (n^2 + 2*n) ≤ ‖q‖ ^ n^2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  calc
    ‖q‖ ^ (n^2 + 2*n) * ‖(qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))⁻¹‖
        ≤ ‖q‖ ^ n^2 * (C1 * C2) :=
      mul_le_mul hqpow hden (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    _ = C1 * C2 * ‖q‖ ^ n^2 := by ring

/-- The Entry 3.5.6 identity. -/
lemma identity_356 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      (ramanujanTheta (q^5) (q^16) - q * ramanujanTheta (q^2) (q^19)) /
        qPochInf (q^2) (q^2) := by
  have h := RNotes.PartII.Chapter03.Entry_3_5_6.firstStatement_proof q hq
  have hleft : (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      RNotes.PartII.Chapter03.Entry_3_5_6.sourceSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * q^(n^2+2*n) /
        (qPoch (q^4) (q^4) n * qPoch (-q) (q^2) (n+1))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_6.sourceTerm q n
    apply tsum_congr
    intro n
    simp [RNotes.PartII.Chapter03.Entry_3_5_6.sourceTerm, qPoch_eq_finiteQPoch]
  have hright : RNotes.PartII.Chapter03.Entry_3_5_6.thetaQuotient q =
      (ramanujanTheta (q^5) (q^16) - q * ramanujanTheta (q^2) (q^19)) /
        qPochInf (q^2) (q^2) := by
    rw [qPochInf_eq_qPochhammerInfinity]
    rfl
  rw [hleft, ← hright]
  exact h

end

end RamanujanLostNotebook.PartII


