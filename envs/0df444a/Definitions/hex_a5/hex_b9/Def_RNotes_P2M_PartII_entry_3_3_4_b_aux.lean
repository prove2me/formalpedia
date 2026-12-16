-- Prove2me | Definitions.hex_a5.hex_b9.Def_RNotes_P2M_PartII_entry_3_3_4_b_aux
-- name    : RNotes_P2M_PartII_entry_3_3_4_b_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:39.816005+00:00
-- url     : https://prove2.me/theorems/a5b9ad36-f096-5f48-a18f-42ee3d27dc42
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_3_4_b_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_3_4_b_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_3_4_b_aux of the rnote repository at ff7e780a.

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_3_4_b`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_3_4.sourceIdentity` (its second component,
`lambertSeries_eq_quadraticSeries`, composed with the first).  The summability
of the two quadratic series is proved directly: the ratio
`(1+q^m)/(1-q^m)` is uniformly bounded for `m > 0`, and the quadratic
exponent dominates `n`.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The ratio `(1+q^m)/(1-q^m)` is uniformly bounded for `m > 0` on the disk. -/
lemma ratio_bound_334 (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) (hm : 0 < m) :
    ‖(1 + q^m)/(1 - q^m)‖ ≤ 2 / (1 - ‖q‖) := by
  have hqpow_lt : ‖q^m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hm)
  have hnum : ‖1 + q^m‖ ≤ 2 := by
    calc ‖1 + q^m‖ ≤ ‖(1:ℂ)‖ + ‖q^m‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [le_of_lt hqpow_lt]
  have hden : 1 - ‖q‖ ≤ ‖1 - q^m‖ := by
    have h := norm_sub_norm_le (1:ℂ) (q^m)
    rw [norm_one, norm_pow] at h
    have hpow : ‖q‖ ^ m ≤ ‖q‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le hm
    linarith
  rw [norm_div]
  have hstep1 : ‖1 + q^m‖ / ‖1 - q^m‖ ≤ 2 / ‖1 - q^m‖ :=
    div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hstep2 : 2 / ‖1 - q^m‖ ≤ 2 / (1 - ‖q‖) :=
    div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hq) hden
  exact hstep1.trans hstep2

/-- Summability of the first quadratic series. -/
lemma first_quad_summable_334 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((1 + q^(3*n+1))/(1 - q^(3*n+1))) * q^(3*n^2+2*n)) := by
  have hgeom : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hC : 0 ≤ 2 / (1 - ‖q‖) := by positivity
  have hmajor : Summable (fun n : ℕ => (2 / (1 - ‖q‖)) * ‖q‖^n) :=
    hgeom.mul_left _
  refine hmajor.of_norm_bounded ?_
  intro n
  have hratio := ratio_bound_334 q hq (3*n+1) (by omega)
  have hpow : ‖q‖^(3*n^2+2*n) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  rw [norm_mul, norm_pow]
  calc
    ‖(1 + q^(3*n+1)) / (1 - q^(3*n+1))‖ * ‖q‖^(3*n^2+2*n)
        ≤ (2 / (1 - ‖q‖)) * ‖q‖^n :=
      mul_le_mul hratio hpow (pow_nonneg (norm_nonneg q) _) hC
    _ = (2 / (1 - ‖q‖)) * ‖q‖^n := rfl

/-- Summability of the second quadratic series. -/
lemma second_quad_summable_334 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((1 + q^(3*n+2))/(1 - q^(3*n+2))) * q^(3*n^2+4*n+1)) := by
  have hgeom : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hC : 0 ≤ 2 / (1 - ‖q‖) := by positivity
  have hmajor : Summable (fun n : ℕ => (2 / (1 - ‖q‖)) * ‖q‖^n) :=
    hgeom.mul_left _
  refine hmajor.of_norm_bounded ?_
  intro n
  have hratio := ratio_bound_334 q hq (3*n+2) (by omega)
  have hpow : ‖q‖^(3*n^2+4*n+1) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  rw [norm_mul, norm_pow]
  calc
    ‖(1 + q^(3*n+2)) / (1 - q^(3*n+2))‖ * ‖q‖^(3*n^2+4*n+1)
        ≤ (2 / (1 - ‖q‖)) * ‖q‖^n :=
      mul_le_mul hratio hpow (pow_nonneg (norm_nonneg q) _) hC
    _ = (2 / (1 - ‖q‖)) * ‖q‖^n := rfl

/-- The Entry 3.3.4 second identity. -/
lemma identity_334b (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((1 + q^(3*n+1))/(1 - q^(3*n+1))) * q^(3*n^2+2*n)) -
      (∑' n : ℕ, ((1 + q^(3*n+2))/(1 - q^(3*n+2))) * q^(3*n^2+4*n+1)) =
      (qPochInf (q^3) (q^3))^3 / qPochInf q q := by
  have h := RNotes.PartII.Chapter03.Entry_3_3_4.sourceIdentity q hq
  have hleft : (∑' n : ℕ, ((1 + q^(3*n+1))/(1 - q^(3*n+1))) * q^(3*n^2+2*n)) =
      RNotes.PartII.Chapter03.Entry_3_3_4.firstQuadraticSeries q := by
    change (∑' n : ℕ, ((1 + q^(3*n+1))/(1 - q^(3*n+1))) * q^(3*n^2+2*n)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_3_4.firstQuadraticTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_3_4.firstQuadraticTerm]
    ring
  have hright : (∑' n : ℕ, ((1 + q^(3*n+2))/(1 - q^(3*n+2))) * q^(3*n^2+4*n+1)) =
      RNotes.PartII.Chapter03.Entry_3_3_4.secondQuadraticSeries q := by
    change (∑' n : ℕ, ((1 + q^(3*n+2))/(1 - q^(3*n+2))) * q^(3*n^2+4*n+1)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_3_4.secondQuadraticTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_3_4.secondQuadraticTerm]
    ring
  have hprod : RNotes.PartII.Chapter03.Entry_3_3_4.sourceProduct q =
      (qPochInf (q^3) (q^3))^3 / qPochInf q q := by
    simp [RNotes.PartII.Chapter03.Entry_3_3_4.sourceProduct,
      qPochInf_eq_qPochhammerInfinity]
  rw [hleft, hright, ← hprod]
  exact h.2.symm.trans h.1.symm

end

end RamanujanLostNotebook.PartII


