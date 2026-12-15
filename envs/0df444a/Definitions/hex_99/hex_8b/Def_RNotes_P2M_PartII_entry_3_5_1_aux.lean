-- Prove2me | Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
-- name    : RNotes_P2M_PartII_entry_3_5_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:32:20.530642+00:00
-- url     : https://prove2.me/theorems/998ba990-a4ba-5746-8a65-5500e20c2163
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_1_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_1_aux of the rnote repository at acdddf1a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_2c.hex_48.Def_RNotes_PartII_Chapter03_Entry_3_5_1
import Definitions.hex_b1.hex_fd.Def_RNotes_PartII_Chapter03_Entry_3_5_2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_1`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_5_1.statement_of_chapterDomain` with the
platform definitions; the translation is by unfolding, plus two summability
obligations (the left series from the uniform reciprocal bound and the
quadratic theta majorant, the right series from the two theta-tail
decomposition of Entry 3.5.2, with the endpoint `q = 0` by finite support).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The platform finite q-Pochhammer symbol at `a = q` is rnote's
`(q; q)_n`. -/
lemma qPoch_q_q_eq_finiteQPochhammer (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  rw [qPoch_eq_finiteQPoch]
  exact RNotesQseries.qPoch_q_eq_qPochhammer q n

/-- The platform infinite q-Pochhammer symbol is rnote's. -/
lemma qPochInf_eq_qPochhammerInfinity (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- Summability of the left (Rogers--Ramanujan) series. -/
lemma left_summable_351 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(n^2) / qPoch q q n) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have htheta : Summable (fun n : ℕ => ‖RNotes.thetaNatTerm q (q^2) n‖) :=
    (RNotes.summable_thetaNatTerm q (q^2) hq2).norm
  have hmajor : Summable (fun n : ℕ => C * ‖RNotes.thetaNatTerm q (q^2) n‖) :=
    htheta.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [qPoch_q_q_eq_finiteQPochhammer]
  simp only [div_eq_mul_inv, norm_mul]
  have hqpow : q^(n^2) = RNotes.thetaNatTerm q (q^2) n := by
    simpa using RNotes.PartII.Chapter03.Entry_3_4_1.quadraticWeight_eq_thetaNatTerm 1 q n
  rw [hqpow]
  have hCn : ‖(RNotes.Upstream.finiteQPochhammer q n)⁻¹‖ ≤ C := by
    rw [← qPoch_q_q_eq_finiteQPochhammer, qPoch_eq_finiteQPoch]
    exact hC n
  calc
    ‖RNotes.thetaNatTerm q (q^2) n‖ * ‖(RNotes.Upstream.finiteQPochhammer q n)⁻¹‖
        ≤ ‖RNotes.thetaNatTerm q (q^2) n‖ * C :=
      mul_le_mul_of_nonneg_left hCn (norm_nonneg _)
    _ = C * ‖RNotes.thetaNatTerm q (q^2) n‖ := mul_comm _ _

/-- Summability of the bilateral right series. -/
lemma right_summable_351 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun z : ℤ => (-1:ℂ)^z * (q^(15*z^2+2*z) + q^(15*z^2+8*z+1))) := by
  have hfun : (fun z : ℤ => (-1:ℂ)^z * (q^(15*z^2+2*z) + q^(15*z^2+8*z+1)))
      = fun z => RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm q z := by
    funext z
    simp [RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm,
      RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent,
      RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent]
  rw [hfun]
  by_cases hq0 : q = 0
  · subst q
    refine summable_of_hasFiniteSupport ((Set.finite_singleton (0:ℤ)).subset ?_)
    intro z hz
    simp only [Function.mem_support, Set.mem_singleton_iff] at hz ⊢
    by_contra hz0
    apply hz
    rw [RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm,
      zero_zpow _ (ne_of_gt (RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent_pos_of_ne_zero z hz0)),
      zero_zpow _ (ne_of_gt (RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent_pos z))]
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
        RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent z := by
      rw [RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent, Int.natCast_natAbs]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
        nlinarith [sq_nonneg z]
      · rw [abs_of_neg hz0]
        nlinarith [sq_nonneg (z + 1)]
    have hz2 : (z.natAbs : ℤ) ≤
        RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent z := by
      rw [RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent, Int.natCast_natAbs]
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0]
        nlinarith [sq_nonneg z]
      · rw [abs_of_neg hz0]
        nlinarith [sq_nonneg (z + 1)]
    have h1 : ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent z)‖
        ≤ ‖q‖ ^ z.natAbs := by
      rw [norm_zpow, ← zpow_natCast ‖q‖ z.natAbs]
      exact zpow_le_zpow_right_of_le_one₀ hqpos hq.le hz1
    have h2 : ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent z)‖
        ≤ ‖q‖ ^ z.natAbs := by
      rw [norm_zpow, ← zpow_natCast ‖q‖ z.natAbs]
      exact zpow_le_zpow_right_of_le_one₀ hqpos hq.le hz2
    have hsign : ‖(-1 : ℂ) ^ z‖ = 1 := by simp [norm_zpow]
    rw [RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm, norm_mul, hsign, one_mul]
    calc
      ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent z) +
          q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent z)‖
          ≤ ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent z)‖ +
            ‖q ^ (RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent z)‖ :=
        norm_add_le _ _
      _ ≤ ‖q‖ ^ z.natAbs + ‖q‖ ^ z.natAbs := add_le_add h1 h2
      _ = 2 * ‖q‖ ^ z.natAbs := by ring

/-- The Entry 3.5.1 identity. -/
lemma entry_3_5_1_eq (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (q^2) (q^2) * (∑' n : ℕ, q^(n^2) / qPoch q q n) =
      ∑' z : ℤ, (-1:ℂ)^z * (q^(15*z^2+2*z) + q^(15*z^2+8*z+1)) := by
  have h := RNotes.PartII.Chapter03.Entry_3_5_1.statement_of_chapterDomain q hq
  have hleft : (∑' n : ℕ, q^(n^2) / qPoch q q n)
      = ∑' n : ℕ, q^(n^2) / RNotes.Upstream.finiteQPochhammer q n := by
    apply tsum_congr
    intro n
    rw [qPoch_q_q_eq_finiteQPochhammer]
  have hright : (∑' z : ℤ, (-1:ℂ)^z * (q^(15*z^2+2*z) + q^(15*z^2+8*z+1)))
      = ∑' z : ℤ, RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm q z := by
    apply tsum_congr
    intro z
    simp [RNotes.PartII.Chapter03.Entry_3_5_1.rightTerm,
      RNotes.PartII.Chapter03.Entry_3_5_1.firstExponent,
      RNotes.PartII.Chapter03.Entry_3_5_1.secondExponent]
  rw [hleft, hright, qPochInf_eq_qPochhammerInfinity]
  simpa [RNotes.PartII.Chapter03.Entry_3_5_1.statement,
    RNotes.PartII.Chapter03.Entry_3_5_1.leftSeries,
    RNotes.PartII.Chapter03.Entry_3_5_1.rightSeries] using h

end

end RamanujanLostNotebook.PartII


