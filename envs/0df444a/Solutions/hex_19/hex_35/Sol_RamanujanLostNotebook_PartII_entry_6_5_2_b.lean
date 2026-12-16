-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_6_5_2_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:34:07.147681+00:00
-- url     : https://prove2.me/submissions/07ed332f-0a72-46e3-82d5-b91c293bbb08

import Definitions.hex_d7.hex_6f.Def_RamanujanLostNotebook_PartII_shared_eulerF
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_df.hex_d2.Def_RNotes_PartII_Chapter06_Entry_6_5_2_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_6_5_2_b`

Title: Even-length general theta quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 6, Entry 6.5.2, p. 137, eq. (6.5.8).
Follows from: `RNotes.PartII.Chapter06.Entry_6_5_2.part02`. rnote proves all four linked formulas (6.5.7) to (6.5.10) of Entry 6.5.2 for every |q|<1 as the conjunction `Entry_6_5_2.entry` (module Entry_6_5_2_Quintuple); the individual parts are the theorems named here. Every denominator is shown nonzero on the disk (Entry_6_5_2.literalAdmissible_of_printedDomain), so the node's hden hypotheses are automatic. Node (6.5.8): sum q^n/(q;q)_(2n) = f(q^5,q^3)/f(-q) with
f(-q) = (q;q)_inf. Theorem is `part02` (statement `part02LiteralStatement`: left series = ramanujanTheta (q^5) (q^3) / qPochhammerInfinity q q).
Difference: Node's eulerF q is the book's f(-q) = qPochInf q q, equal to rnote's qPochhammerInfinity q q.
Difference: Definitions: rnote uses Upstream.finiteQPoch (an abbreviation of RNotesQseries.qPoch, the finite product over k < n of (1 - a q^k)) and RNotes.qPochhammerInfinity (tprod of the same factors) where the node uses qPoch and qPochInf; the translation is by unfolding.
Difference: Summable and Multipliable conjuncts are not stated in rnote's theorem.
-/
namespace RamanujanLostNotebook.PartII

open RNotes hiding ramanujanTheta
open RNotes.PartII.Chapter06.Entry_6_5_2

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq : ∀ (x y : ℂ),
    qPochInf x y = RNotes.qPochhammerInfinity x y := by
  intro x y
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

private lemma firstLeftTerm_summable' (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0) :
    Summable (fun n : ℕ => q ^ n / qPoch q q (2 * n)) := by
  have hinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch q q hq
      (fun n => by rw [← qPoch_eq_finite]; exact hden1 n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hC' : ‖(qPoch q q (2 * n))⁻¹‖ ≤ C := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hC (2 * n)
  exact mul_le_mul rfl.le hC' (norm_nonneg _) (by positivity)

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
open RNotes hiding ramanujanTheta
open RNotes.PartII.Chapter06.Entry_6_5_2
theorem solution (q : ℂ) (hq : ‖q‖ < 1)
    (hden1 : ∀ k : ℕ, qPoch q q k ≠ 0)
    (hden2 : (eulerF q) ≠ 0) :
    (Summable (fun n : ℕ => ((q ^ n) / (qPoch q q (2 * n))))) ∧
    (Summable (fun k : ℤ => (q ^ 5) ^ (k * (k + 1) / 2).toNat * (q ^ 3) ^ (k * (k - 1) / 2).toNat)) ∧
    (Multipliable (fun k : ℕ => 1 - q * q ^ k)) ∧
    ((∑' n : ℕ, ((q ^ n) / (qPoch q q (2 * n)))) = ((ramanujanTheta (q ^ 5) (q ^ 3)) / (eulerF q))) := by
  have h1 : Summable (fun n : ℕ => q ^ n / qPoch q q (2 * n)) :=
    firstLeftTerm_summable' q hq hden1
  have h2 : Summable (fun k : ℤ =>
      (q ^ 5) ^ (k * (k + 1) / 2).toNat * (q ^ 3) ^ (k * (k - 1) / 2).toNat) := by
    have hab : ‖(q ^ 5) * (q ^ 3)‖ < 1 := by
      rw [← pow_add]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have h := RNotes.thetaSummable_of_norm_mul_lt_one (q ^ 5) (q ^ 3) hab
    apply h.congr
    intro k
    simp only [RNotes.ramanujanThetaTerm,
      RNotes.thetaForwardExponent, RNotes.thetaBackwardExponent]
  have h3 : Multipliable (fun k : ℕ => 1 - q * q ^ k) := by
    have h := (RNotes.qPochhammer_converges q q hq).multipliable
    have hfun : RNotes.qPochhammerFactor q q = fun k : ℕ => 1 - q * q ^ k := by
      funext k
      simp [RNotes.qPochhammerFactor]
    rwa [hfun] at h
  have h4 : (∑' n : ℕ, q ^ n / qPoch q q (2 * n)) =
      ramanujanTheta (q ^ 5) (q ^ 3) / eulerF q := by
    have hp := part02 q hq
    unfold part02LiteralStatement at hp
    have hleft : (∑' n : ℕ, q ^ n / qPoch q q (2 * n)) =
        ∑' n : ℕ, firstLeftTerm q n := by
      apply tsum_congr
      intro n
      simp only [firstLeftTerm, qPoch_eq_finite]
    have htheta : RamanujanLostNotebook.PartII.ramanujanTheta (q ^ 5) (q ^ 3) =
        RNotes.ramanujanTheta (q ^ 5) (q ^ 3) := by
      simp only [RamanujanLostNotebook.PartII.ramanujanTheta, RNotes.ramanujanTheta,
        RNotes.ramanujanThetaTerm, RNotes.thetaForwardExponent,
        RNotes.thetaBackwardExponent]
    have heuler : eulerF q = RNotes.qPochhammerInfinity q q := by
      simp [eulerF, qPochInf_eq]
    rw [hleft, htheta, heuler]
    exact hp
  exact ⟨h1, h2, h3, h4⟩
