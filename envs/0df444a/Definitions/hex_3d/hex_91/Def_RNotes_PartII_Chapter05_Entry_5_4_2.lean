-- Prove2me | Definitions.hex_3d.hex_91.Def_RNotes_PartII_Chapter05_Entry_5_4_2
-- name    : RNotes_PartII_Chapter05_Entry_5_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:59:27.259406+00:00
-- url     : https://prove2.me/theorems/3d915c40-8f1e-5603-b092-a7a3056929c6
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_2
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 42 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_2 of the rnote repository at ff7e780a.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_7e.hex_ce.Def_RNotes_PartII_Chapter05_Entry_5_3_4
import Definitions.hex_66.hex_38.Def_RNotes_PartII_Chapter05_Entry_5_4_1
import Mathlib.Analysis.SumOverResidueClass

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.2: source refutation

The source first obtains the signed residue-class expansion

`sum_{n >= 0} q^(9*n^2+3*n) - sum_{m >= 0} q^(9*m^2+15*m+6)`.

After the substitution `m = -j-1`, the second (subtracted) tail is still
negative. Ramanujan's theta function `f(q^12,q^6)`, however, contains the
same negative-index tail with a positive sign. The formalization specializes
Entry 5.4.1 to prove the corrected false-theta identity and refutes the whole
printed statement exactly at `q = 1/2`. It does not use numerical
approximation and does not assert a published erratum.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_2

open RNotes

noncomputable section

private abbrev w : ℂ := Entry_5_3_4.omega

/-- The chapter-wide disk condition inherited by Entry 5.4.2. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left side of Entry 5.4.2. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n * Upstream.finiteQPoch (q ^ 3) (q ^ 3) n *
      q ^ RNotesQseries.triangular n) /
    Upstream.finiteQPoch q q (2 * n + 1)

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- The nonnegative half obtained from the residue class `n ≡ 0 (mod 3)`. -/
def positiveTerm (q : ℂ) (m : ℕ) : ℂ :=
  q ^ (9 * m ^ 2 + 3 * m)

/-- The unsigned tail obtained from the residue class `n ≡ 2 (mod 3)`. -/
def negativeTerm (q : ℂ) (m : ℕ) : ℂ :=
  q ^ (9 * m ^ 2 + 15 * m + 6)

noncomputable def positiveSeries (q : ℂ) : ℂ :=
  ∑' m : ℕ, positiveTerm q m

noncomputable def negativeSeries (q : ℂ) : ℂ :=
  ∑' m : ℕ, negativeTerm q m

/-- The repaired false-theta right side. -/
noncomputable def falseThetaDifference (q : ℂ) : ℂ :=
  positiveSeries q - negativeSeries q

/-- Entry 5.4.2 as printed. -/
def printedStatement (q : ℂ) : Prop :=
  sourceSeries q = ramanujanTheta (q ^ 12) (q ^ 6)

/-- The repaired false-theta identity. -/
def correctedStatement (q : ℂ) : Prop :=
  sourceSeries q = falseThetaDifference q

private theorem cubeRoot_factor (x : ℂ) :
    (1 - Entry_5_3_4.omega * x) *
        (1 - Entry_5_3_4.omega ^ 2 * x) * (1 - x) =
      1 - x ^ 3 := by
  linear_combination
    (-x + x ^ 2) * Entry_5_3_4.omega_quadratic +
      (x ^ 2 - x ^ 3) * Entry_5_3_4.omega_cube

private theorem negOmega_pow_three : (-w) ^ 3 = -1 := by
  change (-Entry_5_3_4.omega) ^ 3 = -1
  rw [neg_pow, Entry_5_3_4.omega_cube]
  norm_num

private theorem negOmegaInv_pow_three : ((-w)⁻¹) ^ 3 = -1 := by
  rw [inv_neg, Entry_5_3_4.omega_inv]
  calc
    (-w ^ 2) ^ 3 = -(w ^ 3) ^ 2 := by ring
    _ = -1 := by rw [Entry_5_3_4.omega_cube]; norm_num

private theorem negOne_pow_three_mul (m : ℕ) :
    (-1 : ℂ) ^ (3 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul]
  norm_num

private theorem negOmega_pow_three_mul (m : ℕ) :
    (-w) ^ (3 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, negOmega_pow_three]

private theorem negOmegaInv_pow_three_mul (m : ℕ) :
    ((-w)⁻¹) ^ (3 * m) = (-1 : ℂ) ^ m := by
  rw [pow_mul, negOmegaInv_pow_three]

/-- The cube-root coefficient in residue class zero. -/
theorem rightTerm_residue_zero (q : ℂ) (m : ℕ) :
    Entry_5_4_1.rightTerm (-w) q (3 * m) =
      (1 - w) * q ^ (9 * m ^ 2 + 3 * m) := by
  rw [Entry_5_4_1.rightTerm, negOne_pow_three_mul,
    show 3 * m + 1 = 3 * m + 1 by rfl, pow_add,
    negOmega_pow_three_mul, negOmegaInv_pow_three_mul]
  have hexp : 3 * m * (3 * m + 1) = 9 * m ^ 2 + 3 * m := by ring
  have heven : (-1 : ℂ) ^ (m * 2) = 1 := by
    rw [show m * 2 = 2 * m by omega, pow_mul]
    norm_num
  rw [hexp]
  ring_nf
  rw [heven]
  ring

/-- The cube-root coefficient vanishes in residue class one. -/
theorem rightTerm_residue_one (q : ℂ) (m : ℕ) :
    Entry_5_4_1.rightTerm (-w) q (3 * m + 1) = 0 := by
  rw [Entry_5_4_1.rightTerm]
  have hout : (-1 : ℂ) ^ (3 * m + 1) = -((-1 : ℂ) ^ m) := by
    rw [pow_add, negOne_pow_three_mul]
    ring
  have ha : (-w) ^ (3 * m + 2) = (-1 : ℂ) ^ m * w ^ 2 := by
    rw [show 3 * m + 2 = 3 * m + 2 by rfl, pow_add,
      negOmega_pow_three_mul]
    ring
  have hai : ((-w)⁻¹) ^ (3 * m + 1) =
      -((-1 : ℂ) ^ m * w ^ 2) := by
    rw [show 3 * m + 1 = 3 * m + 1 by rfl, pow_add,
      negOmegaInv_pow_three_mul, inv_neg, Entry_5_3_4.omega_inv]
    ring
  rw [hout, ha, hai]
  ring

/-- The cube-root coefficient in residue class two. -/
theorem rightTerm_residue_two (q : ℂ) (m : ℕ) :
    Entry_5_4_1.rightTerm (-w) q (3 * m + 2) =
      -(1 - w) * q ^ (9 * m ^ 2 + 15 * m + 6) := by
  rw [Entry_5_4_1.rightTerm]
  have hout : (-1 : ℂ) ^ (3 * m + 2) = (-1 : ℂ) ^ m := by
    rw [show 3 * m + 2 = 3 * m + 2 by rfl, pow_add,
      negOne_pow_three_mul]
    norm_num
  have ha : (-w) ^ (3 * m + 3) = -((-1 : ℂ) ^ m) := by
    rw [show 3 * m + 3 = 3 * m + 3 by rfl, pow_add,
      negOmega_pow_three_mul, negOmega_pow_three]
    ring
  have hai : ((-w)⁻¹) ^ (3 * m + 2) =
      (-1 : ℂ) ^ m * w := by
    rw [show 3 * m + 2 = 3 * m + 2 by rfl, pow_add,
      negOmegaInv_pow_three_mul, inv_neg, Entry_5_3_4.omega_inv]
    calc
      (-1 : ℂ) ^ m * (-w ^ 2) ^ 2 = (-1 : ℂ) ^ m * w ^ 4 := by ring
      _ = (-1 : ℂ) ^ m * w := by
        rw [show w ^ 4 = w ^ 3 * w by ring,
          Entry_5_3_4.omega_cube, one_mul]
  have hexp : (3 * m + 2) * (3 * m + 2 + 1) =
      9 * m ^ 2 + 15 * m + 6 := by ring
  have heven : (-1 : ℂ) ^ (m * 2) = 1 := by
    rw [show m * 2 = 2 * m by omega, pow_mul]
    norm_num
  rw [hout, ha, hai, hexp]
  ring_nf
  rw [heven]
  ring

/-- Cubic root pairing at base `q`, in denominator-free finite-product form. -/
theorem cubeRoot_finitePoch_crossMultiplied (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (Entry_5_3_4.omega * q) q n *
        Upstream.finiteQPoch (Entry_5_3_4.omega ^ 2 * q) q n *
          Upstream.finiteQPoch q q n =
      Upstream.finiteQPoch (q ^ 3) (q ^ 3) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      have hbase : (q ^ 3) ^ n = (q ^ n) ^ 3 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      have hparam : q ^ 3 * (q ^ n) ^ 3 = (q * q ^ n) ^ 3 := by
        ring
      rw [show
        (Upstream.finiteQPoch (Entry_5_3_4.omega * q) q n *
              (1 - Entry_5_3_4.omega * q * q ^ n)) *
            (Upstream.finiteQPoch (Entry_5_3_4.omega ^ 2 * q) q n *
              (1 - Entry_5_3_4.omega ^ 2 * q * q ^ n)) *
            (Upstream.finiteQPoch q q n * (1 - q * q ^ n)) =
          (Upstream.finiteQPoch (Entry_5_3_4.omega * q) q n *
            Upstream.finiteQPoch (Entry_5_3_4.omega ^ 2 * q) q n *
              Upstream.finiteQPoch q q n) *
            ((1 - Entry_5_3_4.omega * (q * q ^ n)) *
              (1 - Entry_5_3_4.omega ^ 2 * (q * q ^ n)) *
                (1 - q * q ^ n)) by ring,
        ih, cubeRoot_factor, hbase, hparam]

private theorem twice_choose_two (m : ℕ) :
    2 * Nat.choose m 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one m)

private theorem positiveExponent (m : ℕ) :
    12 * m + 18 * Nat.choose m 2 = 9 * m ^ 2 + 3 * m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hsq : m ^ 2 = m * (m - 1) + m := by
      calc
        m ^ 2 = m * m := by ring
        _ = m * ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
        _ = m * (m - 1) + m := by ring
    calc
      12 * m + 18 * Nat.choose m 2 =
          12 * m + 9 * (2 * Nat.choose m 2) := by ring
      _ = 12 * m + 9 * (m * (m - 1)) := by rw [twice_choose_two]
      _ = 9 * (m * (m - 1) + m) + 3 * m := by ring
      _ = 9 * m ^ 2 + 3 * m := by rw [hsq]

private theorem negativeExponent (m : ℕ) :
    6 + 24 * m + 18 * Nat.choose m 2 =
      9 * m ^ 2 + 15 * m + 6 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hsq : m ^ 2 = m * (m - 1) + m := by
      calc
        m ^ 2 = m * m := by ring
        _ = m * ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
        _ = m * (m - 1) + m := by ring
    calc
      6 + 24 * m + 18 * Nat.choose m 2 =
          6 + 24 * m + 9 * (2 * Nat.choose m 2) := by ring
      _ = 6 + 24 * m + 9 * (m * (m - 1)) := by rw [twice_choose_two]
      _ = 9 * (m * (m - 1) + m) + 15 * m + 6 := by ring
      _ = 9 * m ^ 2 + 15 * m + 6 := by rw [hsq]

theorem positiveTerm_eq_thetaNatTerm (q : ℂ) (m : ℕ) :
    positiveTerm q m = thetaNatTerm (q ^ 12) (q ^ 18) m := by
  simp only [positiveTerm, thetaNatTerm]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  exact (positiveExponent m).symm

theorem negativeTerm_eq_thetaNatTerm (q : ℂ) (m : ℕ) :
    negativeTerm q m =
      q ^ 6 * thetaNatTerm (q ^ 24) (q ^ 18) m := by
  simp only [negativeTerm, thetaNatTerm]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  simpa [Nat.add_assoc] using (negativeExponent m).symm

private theorem norm_pow_eighteen_lt_one
    (q : ℂ) (hq : sourceDomain q) : ‖q ^ 18‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem sourceTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (sourceTerm q) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (q ^ 3) (q ^ 3) hq3
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨D, hD⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hC0 : 0 ≤ C :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 3) (q ^ 3) 0)).trans (hC 0)
  have hD0 : 0 ≤ D :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hD 0)
  have htri :
      Summable (fun n : ℕ =>
        ‖q ^ RNotesQseries.triangular n‖) := by
    have ht := (summable_thetaNatTerm q q hq).norm
    apply ht.congr
    intro n
    rw [thetaNatTerm, ← pow_add]
    congr 2
    rw [RNotesQseries.triangular,
      forward_triangular_eq_choose_add]
    omega
  have hmajor : Summable (fun n : ℕ =>
      (C * D) * ‖q ^ RNotesQseries.triangular n‖) :=
    htri.mul_left (C * D)
  apply hmajor.of_norm_bounded
  intro n
  rw [sourceTerm, div_eq_mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hCD :
      ‖Upstream.finiteQPoch (q ^ 3) (q ^ 3) n‖ *
          ‖(Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖ ≤ C * D :=
    mul_le_mul (hC n) (hD (2 * n + 1))
      (norm_nonneg _) hC0
  calc
    ‖Upstream.finiteQPoch (q ^ 3) (q ^ 3) n‖ *
          ‖q‖ ^ RNotesQseries.triangular n *
          ‖(Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖ =
        (‖Upstream.finiteQPoch (q ^ 3) (q ^ 3) n‖ *
          ‖(Upstream.finiteQPoch q q (2 * n + 1))⁻¹‖) *
          ‖q‖ ^ RNotesQseries.triangular n := by ring
    _ ≤ (C * D) * ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul_of_nonneg_right hCD
        (pow_nonneg (norm_nonneg q) _)

theorem positiveTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (positiveTerm q) := by
  exact (summable_thetaNatTerm (q ^ 12) (q ^ 18)
    (norm_pow_eighteen_lt_one q hq)).congr
      (fun m => (positiveTerm_eq_thetaNatTerm q m).symm)

theorem negativeTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (negativeTerm q) := by
  exact ((summable_thetaNatTerm (q ^ 24) (q ^ 18)
    (norm_pow_eighteen_lt_one q hq)).mul_left (q ^ 6)).congr
      (fun m => (negativeTerm_eq_thetaNatTerm q m).symm)

/-- Splitting the specialized Laurent series into its three residue classes
produces the false-theta difference with the common cube-root factor. -/
theorem rightSeries_eq_factor_falseThetaDifference
    (q : ℂ) (hq : sourceDomain q) :
    Entry_5_4_1.rightSeries (-w) q =
      (1 - w) * falseThetaDifference q := by
  have ha : Entry_5_4_1.sourceDomain (-w) q := by
    refine ⟨?_, ?_, hq⟩
    · simpa [w] using Entry_5_3_4.omega_ne_zero
    · simpa [w] using Entry_5_3_4.omega_ne_one
  have hs := Entry_5_4_1.rightTerm_summable (-w) q ha
  rw [Entry_5_4_1.rightSeries, Nat.sumByResidueClasses hs 3]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
    decide
  rw [huniv]
  rw [Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  have hval1 : (1 : ZMod 3).val = 1 := by decide
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  rw [hval1, hval2]
  rw [show (∑' m : ℕ, Entry_5_4_1.rightTerm (-w) q (3 * m)) =
      (1 - w) * positiveSeries q by
        rw [positiveSeries, ← tsum_mul_left]
        exact tsum_congr (rightTerm_residue_zero q),
    show (∑' m : ℕ, Entry_5_4_1.rightTerm (-w) q (1 + 3 * m)) = 0 by
      calc
        _ = ∑' m : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          simpa [Nat.add_comm] using rightTerm_residue_one q m
        _ = 0 := tsum_zero,
    show (∑' m : ℕ, Entry_5_4_1.rightTerm (-w) q (2 + 3 * m)) =
      -(1 - w) * negativeSeries q by
        rw [negativeSeries, ← tsum_mul_left]
        apply tsum_congr
        intro m
        simpa [Nat.add_comm, negativeTerm] using rightTerm_residue_two q m,
    falseThetaDifference]
  ring

/-- The printed unilateral summand is exactly Entry 5.4.1 specialized at
`a = -omega`. -/
theorem sourceTerm_eq_specialized_leftTerm
    (q : ℂ) (hq : sourceDomain q) (n : ℕ) :
    sourceTerm q n = Entry_5_4_1.leftTerm (-w) q n := by
  have hD : Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0 := by
    apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    · exact hq
  have hP2 : Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  have hcube := cubeRoot_finitePoch_crossMultiplied q n
  have hsplit := Entry_5_4_1.shiftedQPoch_mul q n
  have hratio :
      Upstream.finiteQPoch (q ^ 3) (q ^ 3) n /
          Upstream.finiteQPoch q q (2 * n + 1) =
        (Upstream.finiteQPoch (w * q) q n *
          Upstream.finiteQPoch (w ^ 2 * q) q n) /
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) := by
    apply (div_eq_div_iff hP2 hD).2
    calc
      Upstream.finiteQPoch (q ^ 3) (q ^ 3) n *
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) =
          (Upstream.finiteQPoch (w * q) q n *
            Upstream.finiteQPoch (w ^ 2 * q) q n *
              Upstream.finiteQPoch q q n) *
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) := by
        rw [hcube]
      _ = (Upstream.finiteQPoch (w * q) q n *
            Upstream.finiteQPoch (w ^ 2 * q) q n) *
          Upstream.finiteQPoch q q (2 * n + 1) := by
        rw [← hsplit]
        ring
  have hwdiv : -q / (-w) = w ^ 2 * q := by
    change -q / (-Entry_5_3_4.omega) = Entry_5_3_4.omega ^ 2 * q
    rw [div_eq_mul_inv, inv_neg, Entry_5_3_4.omega_inv]
    ring
  unfold sourceTerm Entry_5_4_1.leftTerm
  rw [show -(-w) * q = w * q by ring, hwdiv]
  calc
    (-1 : ℂ) ^ n * Upstream.finiteQPoch (q ^ 3) (q ^ 3) n *
          q ^ RNotesQseries.triangular n /
            Upstream.finiteQPoch q q (2 * n + 1) =
        (-1 : ℂ) ^ n *
          (Upstream.finiteQPoch (q ^ 3) (q ^ 3) n /
            Upstream.finiteQPoch q q (2 * n + 1)) *
              q ^ RNotesQseries.triangular n := by ring
    _ = (-1 : ℂ) ^ n *
          ((Upstream.finiteQPoch (w * q) q n *
            Upstream.finiteQPoch (w ^ 2 * q) q n) /
              Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1)) *
                q ^ RNotesQseries.triangular n := by rw [hratio]
    _ = (-1 : ℂ) ^ n * Upstream.finiteQPoch (w * q) q n *
          Upstream.finiteQPoch (w ^ 2 * q) q n /
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) *
              q ^ RNotesQseries.triangular n := by ring

/-- Relation-to-source certificate: the complete unilateral series is the
specialized left side of Entry 5.4.1. -/
theorem sourceSeries_eq_specialized_leftSeries
    (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q = Entry_5_4_1.leftSeries (-w) q := by
  rw [sourceSeries, Entry_5_4_1.leftSeries]
  exact tsum_congr (sourceTerm_eq_specialized_leftTerm q hq)

/-- Corrected form of Entry 5.4.2: the right side is the difference, not the
sum, of the two residue-class tails. -/
theorem correctedIdentity (q : ℂ) (hq : sourceDomain q) :
    correctedStatement q := by
  have ha : Entry_5_4_1.sourceDomain (-w) q := by
    refine ⟨?_, ?_, hq⟩
    · simpa [w] using Entry_5_3_4.omega_ne_zero
    · simpa [w] using Entry_5_3_4.omega_ne_one
  have hsource := sourceSeries_eq_specialized_leftSeries q hq
  have hright := rightSeries_eq_factor_falseThetaDifference q hq
  have hidentity := Entry_5_4_1.identity (-w) q ha
  rw [Entry_5_4_1.statement, show 1 + (-w) = 1 - w by ring,
    ← hsource, hright] at hidentity
  have hfactor : (1 - w : ℂ) ≠ 0 := by
    simpa [w, sub_ne_zero] using Entry_5_3_4.omega_ne_one.symm
  rw [correctedStatement]
  exact mul_left_cancel₀ hfactor hidentity

theorem thetaTerm_nonnegative (q : ℂ) (m : ℕ) :
    ramanujanThetaTerm (q ^ 12) (q ^ 6) (m : ℤ) =
      positiveTerm q m := by
  rw [ramanujanThetaTerm_natCast,
    show q ^ 12 * q ^ 6 = q ^ 18 by rw [← pow_add],
    ← positiveTerm_eq_thetaNatTerm]

theorem thetaTerm_negative_reindexed (q : ℂ) (m : ℕ) :
    ramanujanThetaTerm (q ^ 12) (q ^ 6) (-((m : ℤ) + 1)) =
      negativeTerm q m := by
  rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by omega,
    ramanujanThetaTerm_neg_natCast,
    show q ^ 12 * q ^ 6 = q ^ 18 by rw [← pow_add]]
  simp only [thetaNatTerm, negativeTerm]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  rw [choose_two_succ, show
    6 * (m + 1) + 18 * (Nat.choose m 2 + m) =
      6 + 24 * m + 18 * Nat.choose m 2 by ring]
  exact negativeExponent m

/-- Ramanujan's bilateral theta has the two tails with the same sign. -/
theorem theta_eq_positive_add_negative
    (q : ℂ) (hq : sourceDomain q) :
    ramanujanTheta (q ^ 12) (q ^ 6) =
      positiveSeries q + negativeSeries q := by
  have htheta : ThetaSummable (q ^ 12) (q ^ 6) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [← pow_add]
    exact norm_pow_eighteen_lt_one q hq
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg] at htheta
  have hnegative : Summable
      (fun m : ℕ =>
        ramanujanThetaTerm (q ^ 12) (q ^ 6) (-((m : ℤ) + 1))) := by
    simpa using (summable_nat_add_iff 1).2 htheta.2
  rw [ramanujanTheta, tsum_of_nat_of_neg_add_one htheta.1 hnegative,
    positiveSeries, negativeSeries]
  congr 1
  · exact tsum_congr (thetaTerm_nonnegative q)
  · exact tsum_congr (thetaTerm_negative_reindexed q)

/-- The `m`-th term of the second tail, with the sign produced by the
cube-root specialization retained. -/
def signedNegativeTailTerm (q : ℂ) (m : ℕ) : ℂ :=
  -(q ^ (9 * m ^ 2 + 15 * m + 6))

/-- The first negative-index term of `f(q^12,q^6)` has positive sign. -/
theorem thetaTerm_neg_one (q : ℂ) :
    ramanujanThetaTerm (q ^ 12) (q ^ 6) (-1) = q ^ 6 := by
  norm_num [ramanujanThetaTerm, thetaForwardExponent,
    thetaBackwardExponent]

/-- The reindexing in the printed proof changes an explicitly subtracted
tail into the positive negative-index tail of `f(q^12,q^6)`.  Already at
`q=1/2` and the first tail term these quantities are unequal. -/
theorem sourceReindexing_false :
    signedNegativeTailTerm (1 / 2) 0 ≠
      ramanujanThetaTerm ((1 / 2) ^ 12) ((1 / 2) ^ 6) (-1) := by
  rw [thetaTerm_neg_one]
  norm_num [signedNegativeTailTerm]

/-- At `q = 1/2`, the unsigned second residue-class tail is strictly
positive, hence in particular nonzero. -/
theorem negativeSeries_oneHalf_ne_zero :
    negativeSeries (1 / 2) ≠ 0 := by
  have hq : sourceDomain (1 / 2) := by
    norm_num [sourceDomain, Complex.norm_real]
  have hs := negativeTerm_summable (1 / 2) hq
  have hre : Summable
      (fun m : ℕ => (negativeTerm (1 / 2) m).re) := by
    first | (have hsimpa_aux := hs.map Complex.reCLM Complex.reCLM.continuous; simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hs.map Complex.reCLM Complex.reCLM.continuous; simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hs.map Complex.reCLM Complex.reCLM.continuous
          | (delta Function.comp_apply; simpa only [Function.comp_apply] using hs.map Complex.reCLM Complex.reCLM.continuous)
          | simpa only [Function.comp_apply] using hs.map Complex.reCLM Complex.reCLM.continuous
  have hpos : 0 < ∑' m : ℕ, (negativeTerm (1 / 2) m).re := by
    have hnonneg : ∀ m : ℕ, 0 ≤ (negativeTerm (1 / 2) m).re := by
      intro m
      rw [negativeTerm, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_pow]
      simp only [Complex.ofReal_re]
      positivity
    have hterm : 0 < (negativeTerm (1 / 2) 0).re := by
      norm_num [negativeTerm]
    exact hre.tsum_pos hnonneg 0 hterm
  intro hzero
  have hre_zero : ∑' m : ℕ, (negativeTerm (1 / 2) m).re = 0 := by
    rw [← Complex.re_tsum hs, ← negativeSeries]
    simpa using congrArg Complex.re hzero
  exact (ne_of_gt hpos) hre_zero

/-- Concrete refutation of Entry 5.4.2 as printed. The corrected identity and
the bilateral theta decomposition would force the nonzero second tail to
vanish. -/
theorem printedStatement_oneHalf_false :
    ¬ printedStatement (1 / 2) := by
  intro hprinted
  have hq : sourceDomain (1 / 2) := by
    norm_num [sourceDomain, Complex.norm_real]
  have hcorrected := correctedIdentity (1 / 2) hq
  have htheta := theta_eq_positive_add_negative (1 / 2) hq
  rw [printedStatement] at hprinted
  rw [correctedStatement] at hcorrected
  have heq : falseThetaDifference (1 / 2) =
      ramanujanTheta ((1 / 2) ^ 12) ((1 / 2) ^ 6) :=
    hcorrected.symm.trans hprinted
  rw [falseThetaDifference, htheta] at heq
  apply negativeSeries_oneHalf_ne_zero
  linear_combination (-1 / 2 : ℂ) * heq

end

end RNotes.PartII.Chapter05.Entry_5_4_2


