-- Prove2me | Definitions.hex_89.hex_3e.Def_RNotes_P2M_PartII_entry_3_5_2_aux
-- name    : RNotes_P2M_PartII_entry_3_5_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:33:37.42271+00:00
-- url     : https://prove2.me/theorems/893ebd85-cae2-5c55-aaae-64e7b1b22120
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_2_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_2_aux of the rnote repository at acdddf1a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_b1.hex_fd.Def_RNotes_PartII_Chapter03_Entry_3_5_2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_2`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_5_2.statement_of_chapterDomain`; the two
summability obligations are proved exactly as for `entry_3_5_1` (uniform
reciprocal bound and quadratic theta majorant for the left series, geometric
majorant for the bilateral series), with the exponents of Entry 3.5.2.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the left (second Rogers--Ramanujan) series. -/
lemma left_summable_352 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(n^2+n) / qPoch q q n) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have htheta : Summable (fun n : ℕ => ‖RNotes.thetaNatTerm (q^2) (q^2) n‖) :=
    (RNotes.summable_thetaNatTerm (q^2) (q^2) hq2).norm
  have hmajor : Summable (fun n : ℕ => C * ‖RNotes.thetaNatTerm (q^2) (q^2) n‖) :=
    htheta.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [qPoch_q_q_eq_finiteQPochhammer]
  simp only [div_eq_mul_inv, norm_mul]
  have hqpow : q^(n^2+n) = RNotes.thetaNatTerm (q^2) (q^2) n := by
    have h := RNotes.PartII.Chapter03.Entry_3_4_1.quadraticWeight_eq_thetaNatTerm q q n
    rw [← pow_add, show n + n^2 = n^2 + n by ring, show q*q = q^2 by ring] at h
    exact h
  rw [hqpow]
  have hCn : ‖(RNotes.Upstream.finiteQPochhammer q n)⁻¹‖ ≤ C := by
    rw [← qPoch_q_q_eq_finiteQPochhammer, qPoch_eq_finiteQPoch]
    exact hC n
  calc
    ‖RNotes.thetaNatTerm (q^2) (q^2) n‖ * ‖(RNotes.Upstream.finiteQPochhammer q n)⁻¹‖
        ≤ ‖RNotes.thetaNatTerm (q^2) (q^2) n‖ * C :=
      mul_le_mul_of_nonneg_left hCn (norm_nonneg _)
    _ = C * ‖RNotes.thetaNatTerm (q^2) (q^2) n‖ := mul_comm _ _

/-- Summability of the bilateral right series. -/
lemma right_summable_352 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun z : ℤ => (-1:ℂ)^z * (q^(15*z^2+4*z) + q^(15*z^2+14*z+3))) := by
  have hfun : (fun z : ℤ => (-1:ℂ)^z * (q^(15*z^2+4*z) + q^(15*z^2+14*z+3)))
      = fun z => RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm q z := by
    funext z
    simp [RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm,
      RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent,
      RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent]
  rw [hfun]
  by_cases hq0 : q = 0
  · subst q
    refine summable_of_hasFiniteSupport ((Set.finite_singleton (0:ℤ)).subset ?_)
    intro z hz
    simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
    by_contra hz0
    apply hz
    rw [RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm,
      zero_zpow _ (ne_of_gt (RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent_pos_of_ne_zero z hz0)),
      zero_zpow _ (ne_of_gt (RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent_pos z))]
    ring
  · have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hnat : Summable (fun n : ℕ => ‖q‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hgeo : Summable (fun z : ℤ => ‖q‖ ^ z.natAbs) := by
      apply Summable.of_nat_of_neg_add_one
      · simpa using hnat
      · have heq : (fun n : ℕ => ‖q‖ ^ (-((n : ℤ) + 1)).natAbs)
            = fun n : ℕ => ‖q‖ ^ (n + 1) := by
          funext n
          have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
            have hneg : (-((n : ℤ) + 1)) = -((n+1:ℕ):ℤ) := by push_cast; ring
            rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
          rw [hn]
        show Summable (fun n : ℕ => ‖q‖ ^ (-((n : ℤ) + 1)).natAbs)
        rw [heq]
        exact (summable_nat_add_iff (f := fun n : ℕ => ‖q‖ ^ n) 1).mpr hnat
    have hmajor : Summable (fun z : ℤ => 2 * ‖q‖ ^ z.natAbs) := hgeo.mul_left 2
    refine hmajor.of_norm_bounded ?_
    intro z
    have hz1 : (z.natAbs : ℤ) ≤
        RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent z := by
      rw [RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent, Int.natCast_natAbs]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
        nlinarith [sq_nonneg z]
      · rw [abs_of_neg hz0]
        nlinarith [sq_nonneg (z + 1)]
    have hz2 : (z.natAbs : ℤ) ≤
        RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent z := by
      rw [RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent, Int.natCast_natAbs]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
        nlinarith [sq_nonneg z]
      · rw [abs_of_neg hz0]
        nlinarith [sq_nonneg (z + 1)]
    have h1 : ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent z)‖
        ≤ ‖q‖ ^ z.natAbs := by
      rw [norm_zpow, ← zpow_natCast ‖q‖ z.natAbs]
      exact zpow_le_zpow_right_of_le_one₀ hqpos hq.le hz1
    have h2 : ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent z)‖
        ≤ ‖q‖ ^ z.natAbs := by
      rw [norm_zpow, ← zpow_natCast ‖q‖ z.natAbs]
      exact zpow_le_zpow_right_of_le_one₀ hqpos hq.le hz2
    have hsign : ‖(-1 : ℂ) ^ z‖ = 1 := by simp [norm_zpow]
    rw [RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm, norm_mul, hsign, one_mul]
    calc
      ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent z) +
          q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent z)‖
          ≤ ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent z)‖ +
            ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent z)‖ :=
        norm_add_le _ _
      _ ≤ ‖q‖ ^ z.natAbs + ‖q‖ ^ z.natAbs := add_le_add h1 h2
      _ = 2 * ‖q‖ ^ z.natAbs := by ring

/-- The Entry 3.5.2 identity. -/
lemma entry_3_5_2_eq (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (q^2) (q^2) * (∑' n : ℕ, q^(n^2+n) / qPoch q q n) =
      ∑' z : ℤ, (-1:ℂ)^z * (q^(15*z^2+4*z) + q^(15*z^2+14*z+3)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_5_2.statement_of_chapterDomain q hq
  have hleft : (∑' n : ℕ, q^(n^2+n) / qPoch q q n)
      = ∑' n : ℕ, q^(n^2+n) / RNotes.Upstream.finiteQPochhammer q n := by
    apply tsum_congr
    intro n
    rw [qPoch_q_q_eq_finiteQPochhammer]
  have hright : (∑' z : ℤ, (-1:ℂ)^z * (q^(15*z^2+4*z) + q^(15*z^2+14*z+3)))
      = ∑' z : ℤ, RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm q z := by
    apply tsum_congr
    intro z
    simp [RNotes.PartII.Chapter03.Entry_3_5_2.rightTerm,
      RNotes.PartII.Chapter03.Entry_3_5_2.firstExponent,
      RNotes.PartII.Chapter03.Entry_3_5_2.secondExponent]
  rw [hleft, hright, qPochInf_eq_qPochhammerInfinity]
  simpa [RNotes.PartII.Chapter03.Entry_3_5_2.statement,
    RNotes.PartII.Chapter03.Entry_3_5_2.leftSeries,
    RNotes.PartII.Chapter03.Entry_3_5_2.rightSeries] using h

end

end RamanujanLostNotebook.PartII


