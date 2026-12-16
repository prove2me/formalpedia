-- Prove2me | Definitions.hex_a5.hex_3c.Def_RNotes_P2M_PartII_entry_3_5_3_b_aux
-- name    : RNotes_P2M_PartII_entry_3_5_3_b_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:46:37.381516+00:00
-- url     : https://prove2.me/theorems/a53cab43-a796-565e-b181-b24c816e6d44
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_5_3_b_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_5_3_b_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_5_3_b_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_15.hex_31.Def_RNotes_P2M_PartII_entry_3_5_3_a_aux
import Definitions.hex_e9.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_5_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_5_3_b`.

The node's identity is `equation356` of
`RNotes.PartII.Chapter03.Entry_3_5_3.statement_of_chapterDomain`; the two
balanced-series summability obligations are inherited from
`entry_3_5_3_a_aux`, and the source-series summability is a uniform
reciprocal-product bound times quadratic decay.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The first source exponent, expanded. -/
lemma firstSourceExponent_eq_353 (n : ℕ) :
    RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceExponent n =
      (5*n^2+3*n)/2 := by
  rw [RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceExponent]
  have hlin := two_mul_backwardTriangular_add_353 n
  have hmain : 2 * (4*n + 5*RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n) =
      5*n^2+3*n := by nlinarith [hlin]
  omega

/-- Summability of the first source series of Entry 3.5.3. -/
lemma first_source_summable_353 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1:ℂ)^n * q^((5*n^2+3*n)/2) / qPoch (-(q^2)) (q^5) (n+1)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖-(q^2)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hinf : RNotes.qPochhammerInfinity (-(q^2)) (q^5) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q^2)) (q^5) hq2 hq5
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q^2)) (q^5) hq5 hinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmajor : Summable (fun n : ℕ => C * ‖q‖^n) := hgeom.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  have hden : ‖(qPoch (-(q^2)) (q^5) (n+1))⁻¹‖ ≤ C := by
    rw [qPoch_eq_finiteQPoch]
    exact hC (n+1)
  have hexp : n ≤ (5*n^2+3*n)/2 := by
    have h1 : 5*n^2+3*n = 2*n + (5*n^2+n) := by ring
    rw [h1]
    omega
  have hpow : ‖q‖^((5*n^2+3*n)/2) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  calc
    ‖(-1:ℂ)^n * q^((5*n^2+3*n)/2) / qPoch (-(q^2)) (q^5) (n+1)‖
        = ‖q‖^((5*n^2+3*n)/2) * ‖(qPoch (-(q^2)) (q^5) (n+1))⁻¹‖ := by
          simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, div_eq_mul_inv]
    _ ≤ ‖q‖^n * C :=
      mul_le_mul hpow hden (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    _ = C * ‖q‖^n := by ring

/-- The Entry 3.5.3 equation (3.5.6). -/
lemma identity_353b (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1:ℂ)^n * q^((5*n^2+3*n)/2) / qPoch (-(q^2)) (q^5) (n+1)) =
      ((∑' n : ℕ, q^(n*(15*n+7)/2) * (1 - q^(8*n+4))) / 2 +
        (∑' n : ℕ, q^((15*n^2+13*n+2)/2) * (1 - q^(2*n+1))) / 2) +
        (1:ℂ) * (ramanujanTheta (-(q^2)) (-(q^8)) / (2 * qPochInf (-q) q)) := by
  have h := (RNotes.PartII.Chapter03.Entry_3_5_3.statement_of_chapterDomain q hq).2
  have hleft : (∑' n : ℕ, (-1:ℂ)^n * q^((5*n^2+3*n)/2) /
        qPoch (-(q^2)) (q^5) (n+1)) =
      RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * q^((5*n^2+3*n)/2) /
        qPoch (-(q^2)) (q^5) (n+1)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceTerm,
      qPoch_eq_finiteQPoch]
    rw [firstSourceExponent_eq_353 n]
  have hfirst : (∑' n : ℕ, q^(n*(15*n+7)/2) * (1 - q^(8*n+4))) =
      RNotes.PartII.Chapter03.Entry_3_5_3.firstBalancedSeries q := by
    change (∑' n : ℕ, q^(n*(15*n+7)/2) * (1 - q^(8*n+4))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_3.firstBalancedTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_5_3.firstBalancedTerm]
    rw [show n * (15*n+7) = 15*n^2+7*n by ring, firstTransformedExponent_eq_353 n]
  have hsecond : (∑' n : ℕ, q^((15*n^2+13*n+2)/2) * (1 - q^(2*n+1))) =
      RNotes.PartII.Chapter03.Entry_3_5_3.secondBalancedSeries q := by
    change (∑' n : ℕ, q^((15*n^2+13*n+2)/2) * (1 - q^(2*n+1))) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_5_3.secondBalancedTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_5_3.secondBalancedTerm]
    rw [secondTransformedExponent_eq_353 n]
  have hcorr : ramanujanTheta (-(q^2)) (-(q^8)) / (2 * qPochInf (-q) q) =
      RNotes.PartII.Chapter03.Entry_3_5_3.thetaCorrection q := by
    rw [RNotes.PartII.Chapter03.Entry_3_5_3.thetaCorrection,
      qPochInf_eq_qPochhammerInfinity, ramanujanTheta_eq_RNotes_ramanujanTheta]
  rw [hleft, hfirst, hsecond, hcorr]
  change RNotes.PartII.Chapter03.Entry_3_5_3.firstSourceSeries q =
    RNotes.PartII.Chapter03.Entry_3_5_3.commonHalf q + (1:ℂ) *
      RNotes.PartII.Chapter03.Entry_3_5_3.thetaCorrection q
  rw [h]
  ring

end

end RamanujanLostNotebook.PartII


