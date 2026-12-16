-- Prove2me | Definitions.hex_44.hex_f8.Def_RNotes_P2M_PartII_entry_3_3_2_aux
-- name    : RNotes_P2M_PartII_entry_3_3_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:04.756511+00:00
-- url     : https://prove2.me/theorems/44f870d5-0586-5313-b64e-4aa44b58193c
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_3_2_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_3_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_3_2_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_49.hex_09.Def_RNotes_PartII_Chapter03_Entry_3_3_2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_3_2`.

rnote's `correctedIdentity` covers the case `a != 0`, `b != 0`, `u != 0`; the
node has no nonzeroness hypotheses on `a`, `b`, so the degenerate cases
`a = 0`, `b = 0`, and the scaling obstruction `u = -1` are handled directly.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

open RNotes.PartII.Chapter03

/-- The infinite q-Pochhammer symbol at base `0`. -/
lemma qPochInf_zero_base (x : ℂ) : qPochInf x 0 = 1 - x := by
  rw [qPochInf_eq_qPochhammerInfinity]
  exact RNotes.PartII.Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base x

/-- A finite q-Pochhammer product is nonzero when all its factors are. -/
lemma finiteQPoch_ne_zero_of_factors (x q : ℂ) (n : ℕ)
    (h : ∀ k < n, 1 - x * q ^ k ≠ 0) :
    RNotes.Upstream.finiteQPoch x q n ≠ 0 := by
  induction n with
  | zero => rw [RNotes.Upstream.finiteQPoch_zero]; exact one_ne_zero
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ]
      exact mul_ne_zero (ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

/-- The node's finite-denominator hypothesis is rnote's `DenominatorAdmissible`. -/
lemma denominatorAdmissible_of_hfin (a b u : ℂ) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * b) ^ (n + 1) ≠ 0 ∧ 1 + u * (a * b) ^ (n + 1) ≠ 0) :
    RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u := by
  rw [RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible]
  constructor
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k hk
    have hfac : 1 - (-(a * b) / u) * (a * b) ^ k = (u + (a * b) ^ (k + 1)) / u := by
      rw [pow_succ']
      field_simp [hu]
      ring
    rw [hfac]
    exact div_ne_zero ((hfin k).1) hu
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k hk
    have hfac : 1 - (-(u * (a * b))) * (a * b) ^ k = 1 + u * (a * b) ^ (k + 1) := by
      rw [pow_succ']
      ring
    rw [hfac]
    exact (hfin k).2

/-- Summability of the first Lambert series on rnote's regular locus. -/
lemma firstSeries_summable_nonzero {a b u : ℂ}
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u)
    (hu1 : u + 1 ≠ 0) :
    Summable (fun j : ℕ => RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u j) := by
  have hs := RamanujanOnePsiOne.positiveTerm_summable
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDomain h)
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDenominators h hden)
  have hsTail : Summable (fun j : ℕ =>
      RamanujanOnePsiOne.positiveTerm (-1 / u) (-(a * b) / u) (a * b) a (j + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ =>
      RamanujanOnePsiOne.positiveTerm (-1 / u) (-(a * b) / u) (a * b) a n) 1).2 hs
  have hsTail' : Summable (fun j : ℕ =>
      (u + 1) * RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u j) :=
    hsTail.congr (fun j =>
      RNotes.PartII.Chapter03.Entry_3_3_2.positiveTerm_succ_specialization h hden j)
  exact (summable_mul_left_iff hu1).mp hsTail'

/-- Summability of the second Lambert series on rnote's regular locus. -/
lemma secondSeries_summable_nonzero {a b u : ℂ}
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u)
    (hu1 : u + 1 ≠ 0) :
    Summable (fun j : ℕ => RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u j) := by
  have hs := RamanujanOnePsiOne.negativeTerm_summable
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDomain h)
    (RNotes.PartII.Chapter03.Entry_3_3_2.specializedDenominators h hden)
  have hsTail' : Summable (fun j : ℕ =>
      (u + 1) * RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u j) :=
    hs.congr (fun j =>
      RNotes.PartII.Chapter03.Entry_3_3_2.negativeTerm_specialization h hden j)
  exact (summable_mul_left_iff hu1).mp hsTail'

/-- The Entry 3.3.2 identity on rnote's regular locus. -/
lemma identity_nonzero_332 {a b u : ℂ}
    (h : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u)
    (hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u) :
    ((((qPochInf ((-a) / u) (a * b)) * (qPochInf ((-b) * u) (a * b))) *
        ((qPochInf (a * b) (a * b)) ^ (2))) /
      ((((qPochInf a (a * b)) * (qPochInf b (a * b))) *
        (qPochInf ((-u) * (a * b)) (a * b))) *
        (qPochInf ((-(a * b)) / u) (a * b)))) =
      (1 + (u + 1) * ((∑' n : ℕ,
        RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u n) +
        (∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u n))) := by
  have hid := RNotes.PartII.Chapter03.Entry_3_3_2.correctedIdentity a b u h hden
  have hL : ((qPochInf ((-a) / u) (a * b)) * (qPochInf ((-b) * u) (a * b))) *
        ((qPochInf (a * b) (a * b)) ^ (2)) /
      (((qPochInf a (a * b)) * (qPochInf b (a * b))) *
        (qPochInf ((-u) * (a * b)) (a * b)) *
        (qPochInf ((-(a * b)) / u) (a * b))) =
      RNotes.PartII.Chapter03.Entry_3_3_2.sourceProduct a b u := by
    unfold RNotes.PartII.Chapter03.Entry_3_3_2.sourceProduct
    simp only [qPochInf_eq_qPochhammerInfinity]
    rw [show (-b) * u = -(b * u) by ring,
      show (-u) * (a * b) = -(u * (a * b)) by ring]
  have hR : (1 + (u + 1) * ((∑' n : ℕ,
        RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm a b u n) +
        (∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm a b u n))) =
      1 + (u + 1) * (RNotes.PartII.Chapter03.Entry_3_3_2.firstSeries a b u +
        RNotes.PartII.Chapter03.Entry_3_3_2.secondSeries a b u) := by
    simp only [RNotes.PartII.Chapter03.Entry_3_3_2.firstSeries,
      RNotes.PartII.Chapter03.Entry_3_3_2.secondSeries]
  rw [hL, hR]
  exact hid

/-- The full node statement on rnote's regular locus. -/
lemma statement_nonzero_332 (a b u : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hu : u ≠ 0) (hu1 : u + 1 ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * b) ^ (n + 1) ≠ 0 ∧ 1 + u * (a * b) ^ (n + 1) ≠ 0)
    (hinf : qPochInf a (a * b) * qPochInf b (a * b) * qPochInf (-u * (a * b)) (a * b) *
      qPochInf (-(a * b) / u) (a * b) ≠ 0) :
    Summable (fun n : ℕ =>
      (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))) ∧
    ((((qPochInf ((-a) / u) (a * b)) * (qPochInf ((-b) * u) (a * b))) *
        ((qPochInf (a * b) (a * b)) ^ (2))) /
      ((((qPochInf a (a * b)) * (qPochInf b (a * b))) *
        (qPochInf ((-u) * (a * b)) (a * b))) *
        (qPochInf ((-(a * b)) / u) (a * b)))) =
      ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ,
        (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))))) := by
  have hdom : RNotes.PartII.Chapter03.Entry_3_3_2.correctedDomain a b u :=
    ⟨ha, hb, ha0, hb0, hu⟩
  have hden : RNotes.PartII.Chapter03.Entry_3_3_2.DenominatorAdmissible a b u :=
    denominatorAdmissible_of_hfin a b u hu hfin
  constructor
  · have h1 := firstSeries_summable_nonzero hdom hden hu1
    have h2 := secondSeries_summable_nonzero hdom hden hu1
    simpa only [RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm,
      RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm] using h1.add h2
  · have h1 := firstSeries_summable_nonzero hdom hden hu1
    have h2 := secondSeries_summable_nonzero hdom hden hu1
    have ht : (∑' n : ℕ,
        (((a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) +
          ((b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))))) =
        (∑' n : ℕ, (a ^ (n+1)) / (u + ((a * b) ^ (n+1)))) +
        (∑' n : ℕ, (b ^ (n+1)) / ((1 : ℂ) + (u * ((a * b) ^ (n+1))))) := by
      simpa only [RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm,
        RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm] using h1.tsum_add h2
    rw [ht]
    simpa only [RNotes.PartII.Chapter03.Entry_3_3_2.firstTerm,
      RNotes.PartII.Chapter03.Entry_3_3_2.secondTerm] using identity_nonzero_332 hdom hden

/-- The node statement when `a = 0`. -/
lemma statement_a_zero (b u : ℂ) (hb : ‖b‖ < 1) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (0 * b) ^ (n + 1) ≠ 0 ∧ 1 + u * (0 * b) ^ (n + 1) ≠ 0)
    (hinf : qPochInf 0 (0 * b) * qPochInf b (0 * b) * qPochInf (-u * (0 * b)) (0 * b) *
      qPochInf (-(0 * b) / u) (0 * b) ≠ 0) :
    Summable (fun n : ℕ =>
      ((((0 : ℂ) ^ (n+1)) / (u + ((0 * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (u * ((0 * b) ^ (n+1))))))) ∧
    ((((qPochInf ((-0) / u) (0 * b)) * (qPochInf ((-b) * u) (0 * b))) *
        ((qPochInf (0 * b) (0 * b)) ^ (2))) /
      ((((qPochInf 0 (0 * b)) * (qPochInf b (0 * b))) *
        (qPochInf ((-u) * (0 * b)) (0 * b))) *
        (qPochInf ((-(0 * b)) / u) (0 * b)))) =
      ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ,
        ((((0 : ℂ) ^ (n+1)) / (u + ((0 * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (u * ((0 * b) ^ (n+1))))))))) := by
  have hb1 : b ≠ 1 := by
    intro h
    have h1 : (1 : ℝ) = ‖b‖ := by rw [h]; simp
    linarith [hb]
  have hgeom : (∑' n : ℕ, b ^ (n + 1)) = b * (1 - b)⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one hb, ← tsum_mul_left]
    exact tsum_congr (fun n => by rw [pow_succ]; ring)
  constructor
  · have hsum : Summable (fun n : ℕ => b ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => b ^ n) 1).2
        (summable_geometric_of_norm_lt_one hb)
    refine hsum.congr (fun n => ?_)
    simp
  · have hL : ((qPochInf ((-0) / u) (0 * b)) * (qPochInf ((-b) * u) (0 * b))) *
          ((qPochInf (0 * b) (0 * b)) ^ (2)) /
        (((qPochInf 0 (0 * b)) * (qPochInf b (0 * b))) *
          (qPochInf ((-u) * (0 * b)) (0 * b)) *
          (qPochInf ((-(0 * b)) / u) (0 * b))) = (1 + b * u) / (1 - b) := by
      have h0 : (0 : ℂ) * b = 0 := by ring
      rw [h0]
      simp only [qPochInf_zero_base]
      field_simp [hb1, hu]
      ring
    have hR : ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ,
          ((((0 : ℂ) ^ (n+1)) / (u + ((0 * b) ^ (n+1)))) +
          ((b ^ (n+1)) / ((1 : ℂ) + (u * ((0 * b) ^ (n+1))))))))) =
        1 + (u + 1) * (b * (1 - b)⁻¹) := by
      have h0 : (0 : ℂ) * b = 0 := by ring
      rw [h0]
      simp only [zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, add_zero, zero_add,
        div_one]
      rw [hgeom]
    rw [hL, hR]
    field_simp [hb1]
    ring

/-- The node statement when `b = 0`. -/
lemma statement_b_zero (a u : ℂ) (ha : ‖a‖ < 1) (hu : u ≠ 0)
    (hfin : ∀ n : ℕ, u + (a * 0) ^ (n + 1) ≠ 0 ∧ 1 + u * (a * 0) ^ (n + 1) ≠ 0)
    (hinf : qPochInf a (a * 0) * qPochInf 0 (a * 0) * qPochInf (-u * (a * 0)) (a * 0) *
      qPochInf (-(a * 0) / u) (a * 0) ≠ 0) :
    Summable (fun n : ℕ =>
      (((a ^ (n+1)) / (u + ((a * 0) ^ (n+1)))) +
        (((0 : ℂ) ^ (n+1)) / ((1 : ℂ) + (u * ((a * 0) ^ (n+1))))))) ∧
    ((((qPochInf ((-a) / u) (a * 0)) * (qPochInf ((-0) * u) (a * 0))) *
        ((qPochInf (a * 0) (a * 0)) ^ (2))) /
      ((((qPochInf a (a * 0)) * (qPochInf 0 (a * 0))) *
        (qPochInf ((-u) * (a * 0)) (a * 0))) *
        (qPochInf ((-(a * 0)) / u) (a * 0)))) =
      ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ,
        (((a ^ (n+1)) / (u + ((a * 0) ^ (n+1)))) +
        (((0 : ℂ) ^ (n+1)) / ((1 : ℂ) + (u * ((a * 0) ^ (n+1))))))))) := by
  have ha1 : a ≠ 1 := by
    intro h
    have h1 : (1 : ℝ) = ‖a‖ := by rw [h]; simp
    linarith [ha]
  have hgeom : (∑' n : ℕ, a ^ (n + 1)) = a * (1 - a)⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one ha, ← tsum_mul_left]
    exact tsum_congr (fun n => by rw [pow_succ]; ring)
  constructor
  · have hsum : Summable (fun n : ℕ => a ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => a ^ n) 1).2
        (summable_geometric_of_norm_lt_one ha)
    have hsum' : Summable (fun n : ℕ => a ^ (n + 1) / u) := by
      have h := hsum.mul_left u⁻¹
      refine h.congr (fun n => ?_)
      ring
    refine hsum'.congr (fun n => ?_)
    simp
  · have hL : ((qPochInf ((-a) / u) (a * 0)) * (qPochInf ((-0) * u) (a * 0))) *
          ((qPochInf (a * 0) (a * 0)) ^ (2)) /
        (((qPochInf a (a * 0)) * (qPochInf 0 (a * 0))) *
          (qPochInf ((-u) * (a * 0)) (a * 0)) *
          (qPochInf ((-(a * 0)) / u) (a * 0))) = (1 + a / u) / (1 - a) := by
      have h0 : a * (0 : ℂ) = 0 := by ring
      rw [h0]
      simp only [qPochInf_zero_base]
      field_simp [ha1, hu]
      ring
    have hR : ((1 : ℂ) + ((u + (1 : ℂ)) * (∑' n : ℕ,
          (((a ^ (n+1)) / (u + ((a * 0) ^ (n+1)))) +
          (((0 : ℂ) ^ (n+1)) / ((1 : ℂ) + (u * ((a * 0) ^ (n+1))))))))) =
        1 + (u + 1) * (a * (1 - a)⁻¹ / u) := by
      have h0 : a * (0 : ℂ) = 0 := by ring
      rw [h0]
      simp only [zero_pow (Nat.succ_ne_zero _), zero_div, mul_zero, add_zero, zero_add,
        div_one]
      rw [tsum_div_const, hgeom]
    rw [hL, hR]
    field_simp [ha1, hu]
    ring

/-- The node statement when `u = -1`. -/
lemma statement_u_neg_one (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hfin : ∀ n : ℕ, (-1 : ℂ) + (a * b) ^ (n + 1) ≠ 0 ∧
      1 + (-1 : ℂ) * (a * b) ^ (n + 1) ≠ 0)
    (hinf : qPochInf a (a * b) * qPochInf b (a * b) *
      qPochInf (-(-1 : ℂ) * (a * b)) (a * b) * qPochInf (-(a * b) / (-1 : ℂ)) (a * b) ≠ 0) :
    Summable (fun n : ℕ =>
      (((a ^ (n+1)) / (-1 + ((a * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (-1 * ((a * b) ^ (n+1))))))) ∧
    ((((qPochInf ((-a) / -1) (a * b)) * (qPochInf ((-b) * -1) (a * b))) *
        ((qPochInf (a * b) (a * b)) ^ (2))) /
      ((((qPochInf a (a * b)) * (qPochInf b (a * b))) *
        (qPochInf ((-(-1 : ℂ)) * (a * b)) (a * b))) *
        (qPochInf ((-(a * b)) / -1) (a * b)))) =
      ((1 : ℂ) + ((-1 + (1 : ℂ)) * (∑' n : ℕ,
        (((a ^ (n+1)) / (-1 + ((a * b) ^ (n+1)))) +
        ((b ^ (n+1)) / ((1 : ℂ) + (-1 * ((a * b) ^ (n+1))))))))) := by
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha hb.le
  have hCpos : 0 < 1 - ‖a * b‖ := sub_pos.mpr hab
  constructor
  · have hma : Summable (fun n : ℕ => (1 - ‖a * b‖)⁻¹ * ‖a‖ ^ (n + 1)) :=
      ((summable_nat_add_iff (f := fun n : ℕ => ‖a‖ ^ n) 1).2
        (summable_geometric_of_lt_one (norm_nonneg a) ha)).mul_left _
    have hmb : Summable (fun n : ℕ => (1 - ‖a * b‖)⁻¹ * ‖b‖ ^ (n + 1)) :=
      ((summable_nat_add_iff (f := fun n : ℕ => ‖b‖ ^ n) 1).2
        (summable_geometric_of_lt_one (norm_nonneg b) hb)).mul_left _
    have hmajor : Summable (fun n : ℕ =>
        (1 - ‖a * b‖)⁻¹ * (‖a‖ ^ (n + 1) + ‖b‖ ^ (n + 1))) := by
      have h := hma.add hmb
      simpa only [mul_add] using h
    apply hmajor.of_norm_bounded
    intro n
    have hz : ‖(a * b) ^ (n + 1)‖ ≤ ‖a * b‖ := by
      rw [norm_pow]
      simpa using pow_le_pow_of_le_one (norm_nonneg (a * b)) hab.le
        (Nat.succ_le_succ (Nat.zero_le n))
    have hda : 1 - ‖a * b‖ ≤ ‖(-1 : ℂ) + (a * b) ^ (n + 1)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((a * b) ^ (n + 1))
      rw [norm_one] at h
      have hz' : ‖(1 : ℂ) - (a * b) ^ (n + 1)‖ = ‖(-1 : ℂ) + (a * b) ^ (n + 1)‖ := by
        rw [← norm_neg]
        congr 1
        ring
      rw [hz'] at h
      exact (sub_le_sub_left hz 1).trans h
    have hdb : 1 - ‖a * b‖ ≤ ‖(1 : ℂ) + (-1 * (a * b) ^ (n + 1))‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((a * b) ^ (n + 1))
      rw [norm_one] at h
      have hz' : (1 : ℂ) + (-1 * (a * b) ^ (n + 1)) = 1 - (a * b) ^ (n + 1) := by ring
      rw [hz']
      exact (sub_le_sub_left hz 1).trans h
    calc
      ‖(a ^ (n + 1)) / (-1 + (a * b) ^ (n + 1)) +
          (b ^ (n + 1)) / ((1 : ℂ) + (-1 * (a * b) ^ (n + 1)))‖
          ≤ ‖(a ^ (n + 1)) / (-1 + (a * b) ^ (n + 1))‖ +
              ‖(b ^ (n + 1)) / ((1 : ℂ) + (-1 * (a * b) ^ (n + 1)))‖ := norm_add_le _ _
      _ = ‖a‖ ^ (n + 1) / ‖(-1 : ℂ) + (a * b) ^ (n + 1)‖ +
            ‖b‖ ^ (n + 1) / ‖(1 : ℂ) + (-1 * (a * b) ^ (n + 1))‖ := by
            rw [norm_div, norm_div, norm_pow, norm_pow]
      _ ≤ ‖a‖ ^ (n + 1) / (1 - ‖a * b‖) + ‖b‖ ^ (n + 1) / (1 - ‖a * b‖) := by
            exact add_le_add
              (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg a) _) hCpos hda)
              (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg b) _) hCpos hdb)
      _ = (1 - ‖a * b‖)⁻¹ * (‖a‖ ^ (n + 1) + ‖b‖ ^ (n + 1)) := by
            field_simp
  · have hnumden : qPochInf ((-a) / -1) (a * b) * qPochInf ((-b) * -1) (a * b) *
          (qPochInf (a * b) (a * b)) ^ 2 =
        (qPochInf a (a * b) * qPochInf b (a * b)) *
          qPochInf ((-(-1 : ℂ)) * (a * b)) (a * b) *
            qPochInf ((-(a * b)) / -1) (a * b) := by
      simp only [div_neg, neg_mul, mul_neg, neg_neg, div_one, mul_one, one_mul, neg_zero]
      ring
    have hden : (qPochInf a (a * b) * qPochInf b (a * b)) *
          qPochInf ((-(-1 : ℂ)) * (a * b)) (a * b) *
            qPochInf ((-(a * b)) / -1) (a * b) ≠ 0 := by
      simpa using hinf
    rw [hnumden, div_self hden]
    ring

end
end RamanujanLostNotebook.PartII


