-- Prove2me | Definitions.hex_86.hex_5f.Def_RNotes_PartII_Chapter06_Entry_6_5_1_Proof
-- name    : RNotes_PartII_Chapter06_Entry_6_5_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:22:04.650792+00:00
-- url     : https://prove2.me/theorems/865f649a-2b10-58d2-b4a6-61bd611b70c7
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_1_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 102 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_1_Proof of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_16.hex_a5.Def_RNotes_PartII_Chapter06_Entry_6_3_2
import Definitions.hex_68.hex_a2.Def_RNotes_PartII_Chapter06_Entry_6_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 6.5.1 — proof core (reciprocal even/odd parity route)

Route (ChatGPT Q6900/Q6903): specialize the proved Entry 6.3.2 at `a = I`
and `a = -I` and average.  The averaged left series is the common
`H(q) := ∑ q^n / (-q²; q²)_n`; the odd-theta correction term is odd in `a`
and cancels, while the product denominator is invariant under `I ↔ -I`.
The averaged partial-theta branch collapses (period-four root of unity) to
the two displayed unilateral sums of Entry 6.5.1's formulas (6.5.2)/(6.5.3)
by an even/odd index split.  This file builds that core.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_1

open RNotes
open scoped BigOperators

noncomputable section

/-! ## A. Admissibility at `a = ±I` (open disk witnesses) -/

private theorem minusI_den_admissible (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_1.DenominatorAdmissible (-Complex.I * q) q := by
  intro n
  exact finiteQPoch_ne_zero_of_norm_lt_one
    (-Complex.I * q) q (by simpa [norm_mul] using hq) hq n

private theorem plusI_den_admissible (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_1.DenominatorAdmissible (Complex.I * q) q := by
  intro n
  exact finiteQPoch_ne_zero_of_norm_lt_one
    (Complex.I * q) q (by simpa [norm_mul] using hq) hq n

private theorem literalAdmissible_I (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_2.LiteralAdmissible Complex.I q := by
  constructor
  · exact minusI_den_admissible q hq
  · simpa using plusI_den_admissible q hq

private theorem literalAdmissible_negI (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_2.LiteralAdmissible (-Complex.I) q := by
  constructor
  · simpa using plusI_den_admissible q hq
  · simpa using minusI_den_admissible q hq

private theorem printedDomain_I (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_2.printedDomain Complex.I q := by
  exact ⟨hq, Complex.I_ne_zero⟩

private theorem printedDomain_negI (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_2.printedDomain (-Complex.I) q := by
  exact ⟨hq, neg_ne_zero.mpr Complex.I_ne_zero⟩

/-! ## B. The finite-product doorway `(-I q; q)_n (I q; q)_n = (-q²; q²)_n` -/

private theorem finiteQPoch_I_pair (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-Complex.I * q) q n *
        Upstream.finiteQPoch (Complex.I * q) q n =
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      have hA :
          Upstream.finiteQPoch (-Complex.I * q) q (n + 1) *
              Upstream.finiteQPoch (Complex.I * q) q (n + 1) =
            (Upstream.finiteQPoch (-Complex.I * q) q n *
              Upstream.finiteQPoch (Complex.I * q) q n) *
              ((1 - (-Complex.I * q) * q ^ n) * (1 - (Complex.I * q) * q ^ n)) := by
        rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
        ring
      rw [hA]
      rw [ih]
      rw [Upstream.finiteQPoch_succ]
      have hneg : (-Complex.I * q) * q ^ n = -Complex.I * q ^ (n + 1) := by
        rw [mul_assoc]
        rw [← pow_succ']
      have hpos : (Complex.I * q) * q ^ n = Complex.I * q ^ (n + 1) := by
        rw [mul_assoc]
        rw [← pow_succ']
      have hsq : (Complex.I * q ^ (n + 1)) ^ 2 = -(q ^ (2 * n + 2)) := by
        rw [mul_pow, Complex.I_sq]
        rw [← pow_mul]
        ring
      have hren : (-(q ^ 2)) * (q ^ 2) ^ n = -(q ^ (2 * n + 2)) := by
        calc
          (-(q ^ 2)) * (q ^ 2) ^ n = -((q ^ 2) * (q ^ 2) ^ n) := by ring
          _ = -((q ^ 2) ^ (n + 1)) := by rw [← pow_succ']
          _ = -(q ^ (2 * (n + 1))) := by rw [← pow_mul]
          _ = -(q ^ (2 * n + 2)) := by congr 1
      have hfac : (1 - (-Complex.I * q) * q ^ n) * (1 - (Complex.I * q) * q ^ n) =
          1 - (-(q ^ 2)) * (q ^ 2) ^ n := by
        calc
          (1 - (-Complex.I * q) * q ^ n) * (1 - (Complex.I * q) * q ^ n)
              = (1 + Complex.I * q ^ (n + 1)) * (1 - Complex.I * q ^ (n + 1)) := by
                rw [hneg, hpos]
                ring
          _ = 1 - (Complex.I * q ^ (n + 1)) ^ 2 := by ring
          _ = 1 + q ^ (2 * n + 2) := by rw [hsq]; ring
          _ = 1 - (-(q ^ 2)) * (q ^ 2) ^ n := by rw [hren]; ring
      rw [← hfac]

private theorem finiteQPoch_I_pair_rev (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (Complex.I * q) q n *
        Upstream.finiteQPoch (-Complex.I * q) q n =
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n := by
  rw [mul_comm]
  exact finiteQPoch_I_pair q n

/-- `H(q) := ∑ q^n / (-q²; q²)_n`, the common left series of the two Entry
6.5.1 formulas obtained by averaging Entry 6.3.2 at `a = ±I`. -/
noncomputable def hSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ n / Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n

private theorem literalLeftSeries_I_eq_hSeries (q : ℂ) :
    Entry_6_3_2.literalLeftSeries Complex.I q = hSeries q := by
  rw [Entry_6_3_2.literalLeftSeries, hSeries]
  apply tsum_congr
  intro n
  unfold Entry_6_3_2.literalLeftTerm
  rw [show -((Complex.I : ℂ)⁻¹) * q = Complex.I * q by simp]
  rw [finiteQPoch_I_pair]

private theorem literalLeftSeries_negI_eq_hSeries (q : ℂ) :
    Entry_6_3_2.literalLeftSeries (-Complex.I) q = hSeries q := by
  rw [Entry_6_3_2.literalLeftSeries, hSeries]
  apply tsum_congr
  intro n
  unfold Entry_6_3_2.literalLeftTerm
  rw [show -(-Complex.I) * q = Complex.I * q by ring]
  rw [show -((-Complex.I : ℂ)⁻¹) * q = -Complex.I * q by simp]
  rw [finiteQPoch_I_pair_rev]

/-! ## C. Averaging Entry 6.3.2 at `a = ±I`: the common `H(q)` identity -/

/-- The product denominator is invariant under `I ↦ -I` because its two
infinite factors swap. -/
private theorem product_pair_negI_eq_I (q : ℂ) :
    Entry_6_3_2.aProduct (-Complex.I) q *
        Entry_6_3_2.inverseProduct (-Complex.I) q =
      Entry_6_3_2.aProduct Complex.I q *
        Entry_6_3_2.inverseProduct Complex.I q := by
  unfold Entry_6_3_2.aProduct Entry_6_3_2.inverseProduct
  simp
  ring

/-- The odd-theta correction term is odd in `a` at the two fourth roots of
unity. -/
private theorem oddThetaSeries_negI (q : ℂ) :
    Entry_6_3_2.oddThetaSeries (-Complex.I) q =
      -Entry_6_3_2.oddThetaSeries Complex.I q := by
  rw [Entry_6_3_2.oddThetaSeries, Entry_6_3_2.oddThetaSeries, ← tsum_neg]
  apply tsum_congr
  intro n
  unfold Entry_6_3_2.oddThetaTerm
  have hpow : (-Complex.I : ℂ) ^ (2 * n + 1) =
      -(Complex.I ^ (2 * n + 1)) := by
    rw [neg_pow]
    have hsign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hsign]
    ring
  rw [hpow]
  ring

/-- Averaging the two Entry 6.3.2 specializations at `a = ±I` cancels the
odd-theta correction term and collapses both left series to `hSeries q`. -/
private theorem h_eq_partialTheta_average
    (q : ℂ) (hq : ‖q‖ < 1) :
    hSeries q =
      (1 / 2 : ℂ) *
        ((1 + Complex.I) * Entry_6_3_2.partialThetaSeries Complex.I q +
         (1 - Complex.I) * Entry_6_3_2.partialThetaSeries (-Complex.I) q) := by
  have hI := Entry_6_3_2.regularLocusIdentity
    Complex.I q (printedDomain_I q hq) (literalAdmissible_I q hq)
  have hmI := Entry_6_3_2.regularLocusIdentity
    (-Complex.I) q (printedDomain_negI q hq) (literalAdmissible_negI q hq)

  rw [Entry_6_3_2.literalStatement] at hI hmI
  rw [literalLeftSeries_I_eq_hSeries] at hI
  rw [literalLeftSeries_negI_eq_hSeries] at hmI

  have hprod := product_pair_negI_eq_I q
  have hodd := oddThetaSeries_negI q
  have hcoeff : (1 + (-Complex.I : ℂ)) = (1 - Complex.I) := by ring
  rw [hprod, hodd, hcoeff] at hmI

  calc
    hSeries q = (1 / 2 : ℂ) * (hSeries q + hSeries q) := by ring
    _ = (1 / 2 : ℂ) *
          ((1 + Complex.I) * Entry_6_3_2.partialThetaSeries Complex.I q -
            1 / (Entry_6_3_2.aProduct Complex.I q *
              Entry_6_3_2.inverseProduct Complex.I q) *
              Entry_6_3_2.oddThetaSeries Complex.I q +
            (1 - Complex.I) * Entry_6_3_2.partialThetaSeries (-Complex.I) q -
            1 / (Entry_6_3_2.aProduct Complex.I q *
              Entry_6_3_2.inverseProduct Complex.I q) *
              (-Entry_6_3_2.oddThetaSeries Complex.I q)) := by
          congr 1
          nth_rw 1 [hI]
          nth_rw 1 [hmI]
          ring
    _ = (1 / 2 : ℂ) *
        ((1 + Complex.I) * Entry_6_3_2.partialThetaSeries Complex.I q +
         (1 - Complex.I) * Entry_6_3_2.partialThetaSeries (-Complex.I) q) := by
          ring

/-! ## D. Root-of-unity coefficient and the even/odd split of `H` -/

/-- The averaged root-of-unity coefficient `((1+i)i^{3n} + (1-i)(-i)^{3n})/2`,
with period four. -/
noncomputable def avgCoeff (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) *
    ((1 + Complex.I) * Complex.I ^ (3 * n) +
     (1 - Complex.I) * (-Complex.I) ^ (3 * n))

private theorem avgCoeff_even (n : ℕ) :
    avgCoeff (2 * n) = (-1 : ℂ) ^ n := by
  unfold avgCoeff
  have hI6 : Complex.I ^ 6 = (-1 : ℂ) := by
    norm_num [pow_succ, Complex.I_sq]
  have hmI6 : (-Complex.I : ℂ) ^ 6 = (-1 : ℂ) := by
    norm_num [pow_succ, Complex.I_sq]
  have h1 : Complex.I ^ (3 * (2 * n)) = (-1 : ℂ) ^ n := by
    rw [show 3 * (2 * n) = 6 * n by omega, pow_mul, hI6]
  have h2 : (-Complex.I : ℂ) ^ (3 * (2 * n)) = (-1 : ℂ) ^ n := by
    rw [show 3 * (2 * n) = 6 * n by omega, pow_mul, hmI6]
  rw [h1, h2]
  ring

private theorem avgCoeff_odd (n : ℕ) :
    avgCoeff (2 * n + 1) = (-1 : ℂ) ^ n := by
  unfold avgCoeff
  have hI6 : Complex.I ^ 6 = (-1 : ℂ) := by
    norm_num [pow_succ, Complex.I_sq]
  have hmI6 : (-Complex.I : ℂ) ^ 6 = (-1 : ℂ) := by
    norm_num [pow_succ, Complex.I_sq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hmI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by
    norm_num [pow_succ, Complex.I_sq]
  have h1 : Complex.I ^ (3 * (2 * n + 1)) =
      (-1 : ℂ) ^ n * (-Complex.I) := by
    rw [show 3 * (2 * n + 1) = 6 * n + 3 by omega,
      pow_add, pow_mul, hI6, hI3]
  have h2 : (-Complex.I : ℂ) ^ (3 * (2 * n + 1)) =
      (-1 : ℂ) ^ n * Complex.I := by
    rw [show 3 * (2 * n + 1) = 6 * n + 3 by omega,
      pow_add, pow_mul, hmI6, hmI3]
  rw [h1, h2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The averaged partial-theta summand. -/
noncomputable def averagedPartialThetaTerm (q : ℂ) (n : ℕ) : ℂ :=
  (1 / 2 : ℂ) *
    ((1 + Complex.I) * Entry_6_3_2.partialThetaTerm Complex.I q n +
     (1 - Complex.I) * Entry_6_3_2.partialThetaTerm (-Complex.I) q n)

private theorem averagedPartialThetaTerm_eq
    (q : ℂ) (n : ℕ) :
    averagedPartialThetaTerm q n =
      avgCoeff n *
        q ^ Entry_6_3_2_Auxiliary.partialThetaExponent n *
        (1 + q ^ (2 * n + 1)) := by
  have hI : Entry_6_3_2.partialThetaTerm Complex.I q n =
      Complex.I ^ (3 * n) * q ^ Entry_6_3_2_Auxiliary.partialThetaExponent n *
        (1 + q ^ (2 * n + 1)) := by
    unfold Entry_6_3_2.partialThetaTerm Entry_6_3_2_Auxiliary.partialThetaTerm
    rw [Complex.I_sq]
    ring
  have hmI : Entry_6_3_2.partialThetaTerm (-Complex.I) q n =
      (-Complex.I) ^ (3 * n) * q ^ Entry_6_3_2_Auxiliary.partialThetaExponent n *
        (1 + q ^ (2 * n + 1)) := by
    unfold Entry_6_3_2.partialThetaTerm Entry_6_3_2_Auxiliary.partialThetaTerm
    rw [show (-Complex.I : ℂ) ^ 2 = -1 by rw [neg_sq, Complex.I_sq]]
    ring
  unfold averagedPartialThetaTerm avgCoeff
  rw [hI, hmI]
  ring

private theorem averagedPartialThetaTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (averagedPartialThetaTerm q) := by
  have hI := Entry_6_3_2_Auxiliary.partialThetaTerm_summable Complex.I q hq
  have hmI := Entry_6_3_2_Auxiliary.partialThetaTerm_summable (-Complex.I) q hq
  have hs1 : Summable (fun n : ℕ =>
      (1 + Complex.I) * Entry_6_3_2.partialThetaTerm Complex.I q n) :=
    hI.mul_left (1 + Complex.I)
  have hs2 : Summable (fun n : ℕ =>
      (1 - Complex.I) * Entry_6_3_2.partialThetaTerm (-Complex.I) q n) :=
    hmI.mul_left (1 - Complex.I)
  have hs : Summable (fun n : ℕ =>
      ((1 + Complex.I) * Entry_6_3_2.partialThetaTerm Complex.I q n +
       (1 - Complex.I) * Entry_6_3_2.partialThetaTerm (-Complex.I) q n)) :=
    hs1.add hs2
  convert hs.mul_left (1 / 2 : ℂ) <;> (try rfl)

private theorem hExp_even (n : ℕ) :
    Entry_6_3_2_Auxiliary.partialThetaExponent (2 * n) = n * (6 * n + 1) := by
  rw [Entry_6_3_2_Auxiliary.partialThetaExponent_eq_printed]
  have h3 : 3 * (2 * n) + 1 = 6 * n + 1 := by omega
  rw [h3]
  have hrw : (2 * n) * (6 * n + 1) = 2 * (n * (6 * n + 1)) := by ring
  rw [hrw]
  rw [Nat.mul_div_right (n * (6 * n + 1)) (by norm_num)]

private theorem hExp_odd (n : ℕ) :
    Entry_6_3_2_Auxiliary.partialThetaExponent (2 * n + 1) = (2 * n + 1) * (3 * n + 2) := by
  rw [Entry_6_3_2_Auxiliary.partialThetaExponent_eq_printed]
  have h4 : 3 * (2 * n + 1) + 1 = 6 * n + 4 := by omega
  rw [h4]
  have hrw : (2 * n + 1) * (6 * n + 4) = 2 * ((2 * n + 1) * (3 * n + 2)) := by ring
  rw [hrw]
  rw [Nat.mul_div_right ((2 * n + 1) * (3 * n + 2)) (by norm_num)]

private theorem averaged_even_term (q : ℂ) (n : ℕ) :
    averagedPartialThetaTerm q (2 * n) =
      (-1 : ℂ) ^ n * q ^ (n * (6 * n + 1)) *
        (1 + q ^ (4 * n + 1)) := by
  rw [averagedPartialThetaTerm_eq, avgCoeff_even]
  have h2 : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
  rw [h2, ← hExp_even]

private theorem averaged_odd_term (q : ℂ) (n : ℕ) :
    averagedPartialThetaTerm q (2 * n + 1) =
      (-1 : ℂ) ^ n * q ^ ((2 * n + 1) * (3 * n + 2)) *
        (1 + q ^ (4 * n + 3)) := by
  rw [averagedPartialThetaTerm_eq, avgCoeff_odd]
  have h4 : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by omega
  rw [h4, ← hExp_odd]

private theorem averagedPartialThetaSeries_split
    (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, averagedPartialThetaTerm q n) =
      (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ (n * (6 * n + 1)) *
          (1 + q ^ (4 * n + 1))) +
      (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ ((2 * n + 1) * (3 * n + 2)) *
          (1 + q ^ (4 * n + 3))) := by
  have hs := averagedPartialThetaTerm_summable q hq
  have he : Summable (fun n : ℕ => averagedPartialThetaTerm q (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => averagedPartialThetaTerm q (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' n : ℕ, averagedPartialThetaTerm q (2 * n)) +
      (∑' n : ℕ, averagedPartialThetaTerm q (2 * n + 1)) =
      (∑' n : ℕ, averagedPartialThetaTerm q n) := by
    exact tsum_even_add_odd he ho
  rw [← hsplit]
  congr 1
  · exact tsum_congr (averaged_even_term q)
  · exact tsum_congr (averaged_odd_term q)

/-- The averaged partial-theta linear combination is literally the tsum of
the averaged partial-theta term. -/
private theorem partialTheta_average_eq_tsum
    (q : ℂ) (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) *
        ((1 + Complex.I) * Entry_6_3_2.partialThetaSeries Complex.I q +
         (1 - Complex.I) * Entry_6_3_2.partialThetaSeries (-Complex.I) q) =
      ∑' n : ℕ, averagedPartialThetaTerm q n := by
  have hI := Entry_6_3_2_Auxiliary.partialThetaTerm_summable Complex.I q hq
  have hmI := Entry_6_3_2_Auxiliary.partialThetaTerm_summable (-Complex.I) q hq
  symm
  calc
    (∑' n : ℕ, averagedPartialThetaTerm q n)
        = ∑' n : ℕ,
            (1 / 2 : ℂ) *
              ((1 + Complex.I) *
                  Entry_6_3_2.partialThetaTerm Complex.I q n +
                (1 - Complex.I) *
                  Entry_6_3_2.partialThetaTerm (-Complex.I) q n) := by
          apply tsum_congr
          intro n
          unfold averagedPartialThetaTerm
          rfl
    _ = (1 / 2 : ℂ) * (∑' n : ℕ,
            ((1 + Complex.I) *
                Entry_6_3_2.partialThetaTerm Complex.I q n +
              (1 - Complex.I) *
                Entry_6_3_2.partialThetaTerm (-Complex.I) q n)) := by
          rw [tsum_mul_left]
    _ = (1 / 2 : ℂ) *
          ((∑' n : ℕ, (1 + Complex.I) *
              Entry_6_3_2.partialThetaTerm Complex.I q n) +
           (∑' n : ℕ, (1 - Complex.I) *
              Entry_6_3_2.partialThetaTerm (-Complex.I) q n)) := by
          congr 1
          rw [(hI.mul_left (1 + Complex.I)).tsum_add (hmI.mul_left (1 - Complex.I))]
    _ = (1 / 2 : ℂ) *
          ((1 + Complex.I) * (∑' n : ℕ, Entry_6_3_2.partialThetaTerm Complex.I q n) +
           (1 - Complex.I) * (∑' n : ℕ, Entry_6_3_2.partialThetaTerm (-Complex.I) q n)) := by
          congr 1
          rw [hI.tsum_mul_left (1 + Complex.I)]
          rw [hmI.tsum_mul_left (1 - Complex.I)]

/-- The common `H(q)` identity: the averaged Entry 6.3.2 specializations split
into the two displayed unilateral sums. -/
private theorem h_eq_two_partialThetaSeries
    (q : ℂ) (hq : ‖q‖ < 1) :
    hSeries q =
      (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ (n * (6 * n + 1)) *
          (1 + q ^ (4 * n + 1))) +
      (∑' n : ℕ,
        (-1 : ℂ) ^ n * q ^ ((2 * n + 1) * (3 * n + 2)) *
          (1 + q ^ (4 * n + 3))) := by
  rw [h_eq_partialTheta_average q hq]
  rw [partialTheta_average_eq_tsum q hq]
  exact averagedPartialThetaSeries_split q hq

/-! ## E. Parity projection of `H` and the left-side assembly -/

/-- The `n`-th summand of `hSeries`. -/
noncomputable def hTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n

/-- The first right-hand monomial of the `H`-decomposition. -/
noncomputable def aMono (q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (m * (6 * m + 1)) * (1 + q ^ (4 * m + 1))

/-- The first right-hand unilateral sum of the `H`-decomposition. -/
noncomputable def aSeries (q : ℂ) : ℂ := ∑' m : ℕ, aMono q m

/-- The second right-hand monomial of the `H`-decomposition. -/
noncomputable def bMono (q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ ((2 * m + 1) * (3 * m + 2)) *
    (1 + q ^ (4 * m + 3))

/-- The second right-hand unilateral sum of the `H`-decomposition. -/
noncomputable def bSeries (q : ℂ) : ℂ := ∑' m : ℕ, bMono q m

private theorem norm_q_sq_lt_one (q : ℂ) (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem sq_pow (q : ℂ) (n : ℕ) : (q ^ 2) ^ n = q ^ (2 * n) := by
  rw [← pow_mul]

/-- `hTerm q` is absolutely summable on the chapter disk. -/
private theorem hTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (hTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_q_sq_lt_one q hq
  have hinf : RNotes.qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-(q ^ 2)) (q ^ 2) hq2
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one
        (-(q ^ 2)) (q ^ 2) (by simpa using hq2) hq2 n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q ^ 2)) (q ^ 2) hq2 hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  unfold hTerm
  rw [div_eq_mul_inv]
  rw [norm_mul]
  rw [← norm_pow]
  exact mul_le_mul rfl.le (hC n) (norm_nonneg _) (norm_nonneg _)

/-- `aMono q` is absolutely summable on the chapter disk. -/
private theorem aMono_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (aMono q) := by
  have hgeom : Summable (fun m : ℕ => ‖q‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hscaled : Summable (fun m : ℕ => (2 : ℝ) * ‖q‖ ^ m) := by
    simpa [mul_comm] using hgeom.mul_left (2 : ℝ)
  exact Summable.of_norm_bounded hscaled (by
    intro m
    unfold aMono
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one]
    have hE : ‖q ^ (m * (6 * m + 1))‖ ≤ ‖q‖ ^ m := by
      rw [norm_pow]
      have hsplit : m * (6 * m + 1) = m + 6 * m * m := by ring
      rw [hsplit, pow_add]
      calc
        ‖q‖ ^ m * ‖q‖ ^ (6 * m * m) ≤ ‖q‖ ^ m * 1 := by
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
        _ = ‖q‖ ^ m := by simp
    have hF : ‖1 + q ^ (4 * m + 1)‖ ≤ (2 : ℝ) := by
      have hh := norm_add_le (1 : ℂ) (q ^ (4 * m + 1))
      have hb : ‖q ^ (4 * m + 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have h1n : ‖(1 : ℂ)‖ = 1 := by norm_num
      nlinarith [hh, hb, h1n]
    have hmul : ‖q ^ (m * (6 * m + 1))‖ * ‖1 + q ^ (4 * m + 1)‖ ≤ ‖q‖ ^ m * 2 := by
      exact mul_le_mul hE hF (norm_nonneg _) (by positivity)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)

/-- `(-1)^(m(6m+1)) = (-1)^m`. -/
private theorem neg_one_pow_mul6 (m : ℕ) :
    (-1 : ℂ) ^ (m * (6 * m + 1)) = (-1 : ℂ) ^ m := by
  have hsplit : m * (6 * m + 1) = 6 * m * m + m := by ring
  rw [hsplit, pow_add]
  have h6 : (-1 : ℂ) ^ (6 * m * m) = 1 := by
    rw [show 6 * m * m = 6 * (m * m) by ring, pow_mul]
    norm_num
  rw [h6]
  ring

private theorem neg_one_pow_4m1 (m : ℕ) : (-1 : ℂ) ^ (4 * m + 1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

/-- `aMono (-q) m = q^(m(6m+1)) * (1 - q^(4m+1))`. -/
private theorem aMono_neg (q : ℂ) (m : ℕ) :
    aMono (-q) m = q ^ (m * (6 * m + 1)) * (1 - q ^ (4 * m + 1)) := by
  unfold aMono
  have hE : (-q) ^ (m * (6 * m + 1)) = (-1 : ℂ) ^ m * q ^ (m * (6 * m + 1)) := by
    rw [neg_pow, neg_one_pow_mul6]
  have hF : (-q) ^ (4 * m + 1) = - q ^ (4 * m + 1) := by
    rw [neg_pow, neg_one_pow_4m1]
    ring
  rw [hE, hF]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add]
    have hm : m + m = 2 * m := by omega
    rw [hm, pow_mul]
    norm_num
  rw [← mul_assoc]
  rw [hsq]
  ring

/-- Even index: the paired `aMono` collapse to a single positive monomial. -/
private theorem aMono_pair_even (q : ℂ) (r : ℕ) :
    aMono q (2 * r) + aMono (-q) (2 * r) =
      2 * q ^ ((2 * r) * (6 * (2 * r) + 1)) := by
  rw [aMono_neg]
  unfold aMono
  rw [show (-1 : ℂ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num]
  ring

/-- Odd index: the paired `aMono` collapse to a single negative monomial. -/
private theorem aMono_pair_odd (q : ℂ) (r : ℕ) :
    aMono q (2 * r + 1) + aMono (-q) (2 * r + 1) =
      -2 * q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)) := by
  rw [aMono_neg]
  unfold aMono
  rw [show (-1 : ℂ) ^ (2 * r + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
  ring

private theorem hden_even_const (q : ℂ) (k : ℕ) :
    Upstream.finiteQPoch (-((-q) ^ 2)) ((-q) ^ 2) k =
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k := by
  congr 1
  · ring
  · ring

private theorem hTerm_even_neg (q : ℂ) (n : ℕ) : hTerm (-q) (2 * n) = hTerm q (2 * n) := by
  unfold hTerm
  have hnum : (-q) ^ (2 * n) = q ^ (2 * n) := by
    rw [neg_pow]
    rw [show (-1 : ℂ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num]
    ring
  rw [hnum, hden_even_const]

private theorem hTerm_odd_neg (q : ℂ) (n : ℕ) : hTerm (-q) (2 * n + 1) = - hTerm q (2 * n + 1) := by
  unfold hTerm
  have hnum : (-q) ^ (2 * n + 1) = - (q ^ (2 * n + 1)) := by
    rw [neg_pow]
    have hsign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hsign]
    ring
  rw [hnum, hden_even_const]
  ring

/-- The even reference: `H(q) + H(-q) = 2 * Σ hTerm q (2n)`. -/
private theorem hSeries_add_neg (q : ℂ) (hq : ‖q‖ < 1) :
    hSeries q + hSeries (-q) = 2 * (∑' n : ℕ, hTerm q (2 * n)) := by
  have hqneg : ‖-q‖ < 1 := by simpa using hq
  have he : Summable (fun n => hTerm q (2 * n)) :=
    (hTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n => hTerm q (2 * n + 1)) :=
    (hTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have hte : Summable (fun n => hTerm (-q) (2 * n)) :=
    (hTerm_summable (-q) hqneg).comp_injective (fun _ _ h => by omega)
  have hto : Summable (fun n => hTerm (-q) (2 * n + 1)) :=
    (hTerm_summable (-q) hqneg).comp_injective (fun _ _ h => by omega)
  -- H(q) = even + odd ; H(-q) = even - odd
  have h1 : hSeries q = (∑' n : ℕ, hTerm q (2 * n)) + (∑' n : ℕ, hTerm q (2 * n + 1)) := by
    change (∑' n : ℕ, hTerm q n) =
      (∑' n : ℕ, hTerm q (2 * n)) + (∑' n : ℕ, hTerm q (2 * n + 1))
    exact (tsum_even_add_odd he ho).symm
  have h2 : hSeries (-q) = (∑' n : ℕ, hTerm q (2 * n)) - (∑' n : ℕ, hTerm q (2 * n + 1)) := by
    change (∑' n : ℕ, hTerm (-q) n) =
      (∑' n : ℕ, hTerm q (2 * n)) - (∑' n : ℕ, hTerm q (2 * n + 1))
    rw [← tsum_even_add_odd hte hto]
    rw [sub_eq_add_neg, ← tsum_neg]
    rw [(tsum_congr (hTerm_even_neg q)).symm]
    rw [(tsum_congr (hTerm_odd_neg q)).symm]
  rw [h1, h2]
  ring

/-- The odd reference: `H(q) - H(-q) = 2 * Σ hTerm q (2n+1)`. -/
private theorem hSeries_sub_neg (q : ℂ) (hq : ‖q‖ < 1) :
    hSeries q - hSeries (-q) = 2 * (∑' n : ℕ, hTerm q (2 * n + 1)) := by
  have hqneg : ‖-q‖ < 1 := by simpa using hq
  have he : Summable (fun n => hTerm q (2 * n)) :=
    (hTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n => hTerm q (2 * n + 1)) :=
    (hTerm_summable q hq).comp_injective (fun _ _ h => by omega)
  have hte : Summable (fun n => hTerm (-q) (2 * n)) :=
    (hTerm_summable (-q) hqneg).comp_injective (fun _ _ h => by omega)
  have hto : Summable (fun n => hTerm (-q) (2 * n + 1)) :=
    (hTerm_summable (-q) hqneg).comp_injective (fun _ _ h => by omega)
  have h1 : hSeries q = (∑' n : ℕ, hTerm q (2 * n)) + (∑' n : ℕ, hTerm q (2 * n + 1)) := by
    change (∑' n : ℕ, hTerm q n) =
      (∑' n : ℕ, hTerm q (2 * n)) + (∑' n : ℕ, hTerm q (2 * n + 1))
    exact (tsum_even_add_odd he ho).symm
  have h2 : hSeries (-q) = (∑' n : ℕ, hTerm q (2 * n)) - (∑' n : ℕ, hTerm q (2 * n + 1)) := by
    change (∑' n : ℕ, hTerm (-q) n) =
      (∑' n : ℕ, hTerm q (2 * n)) - (∑' n : ℕ, hTerm q (2 * n + 1))
    rw [← tsum_even_add_odd hte hto]
    rw [sub_eq_add_neg, ← tsum_neg]
    rw [(tsum_congr (hTerm_even_neg q)).symm]
    rw [(tsum_congr (hTerm_odd_neg q)).symm]
  rw [h1, h2]
  ring

/-- The left side of part01 at `q^2` is the even part of `H`. -/
private theorem firstLeftSeries_q2_eq_even_h (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, Entry_6_5_1.firstLeftTerm (q ^ 2) n) =
      (1 / 2 : ℂ) * (hSeries q + hSeries (-q)) := by
  rw [hSeries_add_neg q hq]
  have hterm : (∑' n : ℕ, hTerm q (2 * n)) =
      ∑' n : ℕ, Entry_6_5_1.firstLeftTerm (q ^ 2) n := by
    apply tsum_congr
    intro n
    unfold hTerm Entry_6_5_1.firstLeftTerm
    rw [sq_pow]
  rw [← hterm]
  ring

/-- The odd left series of part02 at `q^2` (times `q`) equals the odd part of
`H`. -/
private theorem q_mul_secondLeftSeries_q2_eq_odd_h (q : ℂ) (hq : ‖q‖ < 1) :
    q * (∑' n : ℕ, Entry_6_5_1.secondLeftTerm (q ^ 2) n) =
      (1 / 2 : ℂ) * (hSeries q - hSeries (-q)) := by
  rw [hSeries_sub_neg q hq]
  have hterm : (∑' n : ℕ, hTerm q (2 * n + 1)) =
      q * (∑' n : ℕ, Entry_6_5_1.secondLeftTerm (q ^ 2) n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold hTerm Entry_6_5_1.secondLeftTerm
    rw [sq_pow]
    rw [← mul_div_assoc]
    rw [← pow_succ']
  rw [← hterm]
  ring

/-! ## F. Even/odd extraction of the `H`-decomposition -/

/-- Even part of the first `H`-decomposition sum. -/
private theorem aSeries_even (q : ℂ) (hq : ‖q‖ < 1) :
    (aSeries q + aSeries (-q)) / 2 =
      (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) -
      (∑' r : ℕ,
        q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1))) := by
  have hqneg : ‖-q‖ < 1 := by simpa using hq
  let F : ℕ → ℂ := fun m => aMono q m + aMono (-q) m
  have hs_m : Summable F :=
    (aMono_summable q hq).add (aMono_summable (-q) hqneg)
  have hs_even : Summable (fun r : ℕ => F (2 * r)) :=
    hs_m.comp_injective (fun _ _ h => by omega)
  have hs_odd : Summable (fun r : ℕ => F (2 * r + 1)) :=
    hs_m.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' r : ℕ, F (2 * r)) + (∑' r : ℕ, F (2 * r + 1)) =
      ∑' m : ℕ, F m :=
    tsum_even_add_odd hs_even hs_odd
  have hrecomb : aSeries q + aSeries (-q) = ∑' m : ℕ, F m := by
    rw [aSeries, aSeries]
    exact ((aMono_summable q hq).tsum_add (aMono_summable (-q) hqneg)).symm
  have hEven : (∑' r : ℕ, F (2 * r)) = 2 * (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    exact aMono_pair_even q r
  have hOdd : (∑' r : ℕ, F (2 * r + 1)) =
      -2 * (∑' r : ℕ,
        q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    exact aMono_pair_odd q r
  calc
    (aSeries q + aSeries (-q)) / 2 = (∑' m : ℕ, F m) / 2 := by rw [hrecomb]
    _ = ((∑' r : ℕ, F (2 * r)) + (∑' r : ℕ, F (2 * r + 1))) / 2 := by rw [← hsplit]
    _ = (2 * (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) +
        (-2) * (∑' r : ℕ,
          q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)))) / 2 := by
        rw [hEven, hOdd]
    _ = (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) -
        (∑' r : ℕ,
          q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1))) := by
        ring

/-- `bMono q` is absolutely summable on the chapter disk. -/
private theorem bMono_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (bMono q) := by
  have hgeom : Summable (fun m : ℕ => ‖q‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hscaled : Summable (fun m : ℕ => (2 : ℝ) * ‖q‖ ^ m) := by
    simpa [mul_comm] using hgeom.mul_left (2 : ℝ)
  exact Summable.of_norm_bounded hscaled (by
    intro m
    unfold bMono
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one]
    have hE : ‖q ^ ((2 * m + 1) * (3 * m + 2))‖ ≤ ‖q‖ ^ m := by
      rw [norm_pow]
      have hsplit : (2 * m + 1) * (3 * m + 2) = m + (6 * m * m + 6 * m + 2) := by ring
      rw [hsplit, pow_add]
      calc
        ‖q‖ ^ m * ‖q‖ ^ (6 * m * m + 6 * m + 2) ≤ ‖q‖ ^ m * 1 := by
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
        _ = ‖q‖ ^ m := by simp
    have hF : ‖1 + q ^ (4 * m + 3)‖ ≤ (2 : ℝ) := by
      have hh := norm_add_le (1 : ℂ) (q ^ (4 * m + 3))
      have hb : ‖q ^ (4 * m + 3)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have h1n : ‖(1 : ℂ)‖ = 1 := by norm_num
      nlinarith [hh, hb, h1n]
    have hmul : ‖q ^ ((2*m+1)*(3*m+2))‖ * ‖1 + q^(4*m+3)‖ ≤ ‖q‖ ^ m * 2 := by
      exact mul_le_mul hE hF (norm_nonneg _) (by positivity)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)

/-- `(-1)^((2m+1)(3m+2)) = (-1)^m`. -/
private theorem neg_one_pow_bm (m : ℕ) :
    (-1 : ℂ) ^ ((2 * m + 1) * (3 * m + 2)) = (-1 : ℂ) ^ m := by
  have hsplit : (2 * m + 1) * (3 * m + 2) = m + 2 * (3 * m * m + 3 * m + 1) := by ring
  rw [hsplit, pow_add]
  have heven : (-1 : ℂ) ^ (2 * (3 * m * m + 3 * m + 1)) = 1 := by
    rw [pow_mul]
    norm_num
  rw [heven]
  ring

private theorem neg_one_pow_4m3 (m : ℕ) : (-1 : ℂ) ^ (4 * m + 3) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

/-- `bMono (-q) m = q^((2m+1)(3m+2)) * (1 - q^(4m+3))`. -/
private theorem bMono_neg (q : ℂ) (m : ℕ) :
    bMono (-q) m = q ^ ((2 * m + 1) * (3 * m + 2)) * (1 - q ^ (4 * m + 3)) := by
  unfold bMono
  have hE : (-q) ^ ((2 * m + 1) * (3 * m + 2)) =
      (-1 : ℂ) ^ m * q ^ ((2 * m + 1) * (3 * m + 2)) := by
    rw [neg_pow, neg_one_pow_bm]
  have hF : (-q) ^ (4 * m + 3) = - q ^ (4 * m + 3) := by
    rw [neg_pow, neg_one_pow_4m3]
    ring
  rw [hE, hF]
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add]
    have hm : m + m = 2 * m := by omega
    rw [hm, pow_mul]
    norm_num
  rw [← mul_assoc]
  rw [hsq]
  ring

/-- Even index: the paired `bMono` collapse to a single positive monomial. -/
private theorem bMono_pair_even (q : ℂ) (r : ℕ) :
    bMono q (2 * r) + bMono (-q) (2 * r) =
      2 * q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2)) := by
  rw [bMono_neg]
  unfold bMono
  rw [show (-1 : ℂ) ^ (2 * r) = 1 by rw [pow_mul]; norm_num]
  ring

/-- Odd index: the paired `bMono` collapse to a single negative monomial. -/
private theorem bMono_pair_odd (q : ℂ) (r : ℕ) :
    bMono q (2 * r + 1) + bMono (-q) (2 * r + 1) =
      -2 * q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3)) := by
  rw [bMono_neg]
  unfold bMono
  rw [show (-1 : ℂ) ^ (2 * r + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
  ring

/-- Even part of the second `H`-decomposition sum. -/
private theorem bSeries_even (q : ℂ) (hq : ‖q‖ < 1) :
    (bSeries q + bSeries (-q)) / 2 =
      (∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) -
      (∑' r : ℕ,
        q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) := by
  have hqneg : ‖-q‖ < 1 := by simpa using hq
  let F : ℕ → ℂ := fun m => bMono q m + bMono (-q) m
  have hs_m : Summable F :=
    (bMono_summable q hq).add (bMono_summable (-q) hqneg)
  have hs_even : Summable (fun r : ℕ => F (2 * r)) :=
    hs_m.comp_injective (fun _ _ h => by omega)
  have hs_odd : Summable (fun r : ℕ => F (2 * r + 1)) :=
    hs_m.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' r : ℕ, F (2 * r)) + (∑' r : ℕ, F (2 * r + 1)) =
      ∑' m : ℕ, F m :=
    tsum_even_add_odd hs_even hs_odd
  have hrecomb : bSeries q + bSeries (-q) = ∑' m : ℕ, F m := by
    rw [bSeries, bSeries]
    exact ((bMono_summable q hq).tsum_add (bMono_summable (-q) hqneg)).symm
  have hEven : (∑' r : ℕ, F (2 * r)) =
      2 * (∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    exact bMono_pair_even q r
  have hOdd : (∑' r : ℕ, F (2 * r + 1)) =
      -2 * (∑' r : ℕ,
        q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    exact bMono_pair_odd q r
  calc
    (bSeries q + bSeries (-q)) / 2 = (∑' m : ℕ, F m) / 2 := by rw [hrecomb]
    _ = ((∑' r : ℕ, F (2 * r)) + (∑' r : ℕ, F (2 * r + 1))) / 2 := by rw [← hsplit]
    _ = (2 * (∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) +
        (-2) * (∑' r : ℕ,
          q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3)))) / 2 := by
        rw [hEven, hOdd]
    _ = (∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) -
        (∑' r : ℕ,
          q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) := by
        ring

/-! ## G. Right side of part01 at `q²` -/

/-- A unitary monomial stream `∑ q^(e r)` is summable when `r ≤ e r`. -/
private theorem monoGeom_summable (q : ℂ) (hq : ‖q‖ < 1) (e : ℕ → ℕ)
    (he : ∀ r : ℕ, r ≤ e r) :
    Summable (fun r : ℕ => q ^ (e r)) := by
  exact Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) (
    fun r => by
      rw [norm_pow]
      have hsplit : e r = r + (e r - r) := (Nat.add_sub_of_le (he r)).symm
      rw [hsplit, pow_add]
      calc
        ‖q‖ ^ r * ‖q‖ ^ (e r - r) ≤ ‖q‖ ^ r * 1 := by
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (by positivity)
        _ = ‖q‖ ^ r := by simp)

private theorem r_le_mul (r : ℕ) (a : ℕ) (ha : 1 ≤ a) : r ≤ r * a := by
  exact le_mul_of_one_le_right (show (0 : ℕ) ≤ r by omega) ha

private theorem e1_r_le (r : ℕ) : r ≤ (2 * r) * (6 * (2 * r) + 1) := by
  have h1 : r ≤ 2 * r := by omega
  have h2 : 2 * r ≤ (2 * r) * (6 * (2 * r) + 1) := by
    exact r_le_mul (2 * r) (6 * (2 * r) + 1) (by omega)
  exact Nat.le_trans h1 h2

private theorem e3_r_le (r : ℕ) : r ≤ (2 * (2 * r) + 1) * (3 * (2 * r) + 2) := by
  have h1 : r ≤ 2 * r := by omega
  have h2 : 2 * r ≤ (2 * (2 * r) + 1) * (3 * (2 * r) + 2) := by
    have hb : 2 * (2 * r) + 1 ≥ 2 * r := by omega
    have hc : 3 * (2 * r) + 2 ≥ 1 := by omega
    have hm : (2 * (2 * r) + 1) * (3 * (2 * r) + 2) ≥ (2 * r) * 1 := by
      exact Nat.mul_le_mul hb hc
    linarith
  exact Nat.le_trans h1 h2

private theorem e2_r_le (r : ℕ) :
    r ≤ (2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1) := by
  have h1 : r ≤ (2 * r) + 1 := by omega
  have h2 : (2 * r) + 1 ≤ (2 * r + 1) * (6 * (2 * r + 1) + 1) := by
    have hc : 6 * (2 * r + 1) + 1 ≥ 1 := by omega
    have hm : (2 * r + 1) * (6 * (2 * r + 1) + 1) ≥ (2 * r + 1) * 1 := by
      exact Nat.mul_le_mul_left (2 * r + 1) hc
    linarith
  exact Nat.le_trans h1 (Nat.le_trans h2
    (by omega : (2 * r + 1) * (6 * (2 * r + 1) + 1) ≤
      (2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)))

private theorem e4_r_le (r : ℕ) :
    r ≤ (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3) := by
  have h1 : r ≤ 2 * r := by omega
  have h2 : 2 * r ≤ (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) := by
    have hb : 2 * (2 * r + 1) + 1 ≥ 2 * r := by omega
    have hc : 3 * (2 * r + 1) + 2 ≥ 1 := by omega
    have hm : (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) ≥ (2 * r) * 1 := by
      exact Nat.mul_le_mul hb hc
    linarith
  exact Nat.le_trans h1 (Nat.le_trans h2
    (by omega : (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) ≤
      (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3)))

private theorem frTerm_q2_eq (q : ℂ) (r : ℕ) :
    q ^ ((2 * r) * (6 * (2 * r) + 1)) -
      q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3)) =
    Entry_6_5_1.firstRightTerm (q ^ 2) r := by
  unfold Entry_6_5_1.firstRightTerm
  rw [show (q ^ 2) ^ (12 * r ^ 2 + r) = q ^ (2 * (12 * r ^ 2 + r)) by rw [← pow_mul]]
  rw [show (q ^ 2) ^ (22 * r + 11) = q ^ (2 * (22 * r + 11)) by rw [← pow_mul]]
  rw [mul_sub]
  have hX : (2 * r) * (6 * (2 * r) + 1) = 2 * (12 * r ^ 2 + r) := by ring
  have hY :
      (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3) =
        2 * (12 * r ^ 2 + r) + 2 * (22 * r + 11) := by ring
  rw [hX, hY]
  rw [← pow_add]
  ring

private theorem srTerm_q2_eq (q : ℂ) (r : ℕ) :
    q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2)) -
      q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)) =
    (q ^ 2) * Entry_6_5_1.secondRightTerm (q ^ 2) r := by
  unfold Entry_6_5_1.secondRightTerm
  rw [show (q ^ 2) ^ (12 * r ^ 2 + 7 * r) = q ^ (2 * (12 * r ^ 2 + 7 * r)) by rw [← pow_mul]]
  rw [show (q ^ 2) ^ (10 * r + 5) = q ^ (2 * (10 * r + 5)) by rw [← pow_mul]]
  rw [mul_sub]
  have hX : (2 * (2 * r) + 1) * (3 * (2 * r) + 2) = 2 * (12 * r ^ 2 + 7 * r) + 2 := by ring
  have hY :
      (2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1) =
        2 * (12 * r ^ 2 + 7 * r) + 2 + 2 * (10 * r + 5) := by ring
  rw [hX, hY]
  rw [← pow_add]
  ring

/-- The even part of `H`, regrouped, is the right side of part01 at `q²`. -/
private theorem h_even_decomp (q : ℂ) (hq : ‖q‖ < 1) :
    (hSeries q + hSeries (-q)) / 2 =
      (∑' r : ℕ, Entry_6_5_1.firstRightTerm (q ^ 2) r) +
        (q ^ 2) * (∑' r : ℕ, Entry_6_5_1.secondRightTerm (q ^ 2) r) := by
  have h1 : hSeries q = aSeries q + bSeries q := h_eq_two_partialThetaSeries q hq
  have h2 : hSeries (-q) = aSeries (-q) + bSeries (-q) :=
    h_eq_two_partialThetaSeries (-q) (by simpa using hq)
  have hsum : (hSeries q + hSeries (-q)) / 2 =
      (aSeries q + aSeries (-q)) / 2 + (bSeries q + bSeries (-q)) / 2 := by
    rw [h1, h2]
    ring
  rw [hsum]
  have hsA1 : Summable (fun r : ℕ => q ^ ((2 * r) * (6 * (2 * r) + 1))) :=
    monoGeom_summable q hq (fun r => (2 * r) * (6 * (2 * r) + 1)) e1_r_le
  have hsB2 : Summable (fun r : ℕ =>
      q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) :=
    monoGeom_summable q hq (fun r =>
      (2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3)) e4_r_le
  have hsB1 : Summable (fun r : ℕ => q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) :=
    monoGeom_summable q hq (fun r => (2 * (2 * r) + 1) * (3 * (2 * r) + 2)) e3_r_le
  have hsA2 : Summable (fun r : ℕ =>
      q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1))) :=
    monoGeom_summable q hq (fun r =>
      (2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)) e2_r_le
  have hcomb1 :
      (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) -
        (∑' r : ℕ,
          q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) =
      (∑' r : ℕ, Entry_6_5_1.firstRightTerm (q ^ 2) r) := by
    rw [← (hsA1.tsum_sub hsB2)]
    apply tsum_congr
    intro r
    exact frTerm_q2_eq q r
  have hcomb2 :
      (∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) -
        (∑' r : ℕ,
          q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1))) =
      (q ^ 2) * (∑' r : ℕ, Entry_6_5_1.secondRightTerm (q ^ 2) r) := by
    rw [← (hsB1.tsum_sub hsA2)]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    exact srTerm_q2_eq q r
  have hre : (aSeries q + aSeries (-q)) / 2 + (bSeries q + bSeries (-q)) / 2 =
      (∑' r : ℕ, q ^ ((2 * r) * (6 * (2 * r) + 1))) -
        (∑' r : ℕ,
          q ^ ((2 * (2 * r + 1) + 1) * (3 * (2 * r + 1) + 2) + (4 * (2 * r + 1) + 3))) +
      ((∑' r : ℕ, q ^ ((2 * (2 * r) + 1) * (3 * (2 * r) + 2))) -
        (∑' r : ℕ,
          q ^ ((2 * r + 1) * (6 * (2 * r + 1) + 1) + (4 * (2 * r + 1) + 1)))) := by
    rw [aSeries_even q hq, bSeries_even q hq]
    ring
  rw [hre, hcomb1, hcomb2]

/-- The part01 (formula 6.5.2) statement at argument `q²`. -/
private theorem part01_sq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_5_1.part01LiteralStatement (q ^ 2) := by
  unfold Entry_6_5_1.part01LiteralStatement
  rw [firstLeftSeries_q2_eq_even_h q hq]
  rw [show (1 / 2 : ℂ) * (hSeries q + hSeries (-q)) = (hSeries q + hSeries (-q)) / 2 by ring]
  exact h_even_decomp q hq

/-- `(q.sqrt) ^ 2 = q`. -/
private theorem sqrt_sq (q : ℂ) : (Complex.sqrt q) ^ 2 = q := by
  by_cases h : q = 0
  · subst q
    simp
  · unfold Complex.sqrt
    rw [pow_two]
    rw [← Complex.cpow_add (2⁻¹ : ℂ) (2⁻¹ : ℂ) h]
    rw [show (2⁻¹ : ℂ) + 2⁻¹ = (1 : ℂ) by norm_num]
    rw [Complex.cpow_one]

/-- `‖q.sqrt‖ ^ 2 = ‖q‖`. -/
private theorem sqrt_norm_sq (q : ℂ) : ‖Complex.sqrt q‖ ^ 2 = ‖q‖ := by
  calc
    ‖Complex.sqrt q‖ ^ 2 = ‖(Complex.sqrt q) ^ 2‖ := by rw [← norm_pow]
    _ = ‖q‖ := by rw [sqrt_sq]

/-- The principal square root of a disk point lies in the disk. -/
private theorem sqrt_lt_one (q : ℂ) (hq : ‖q‖ < 1) : ‖q.sqrt‖ < 1 := by
  have hnonneg : 0 ≤ ‖q.sqrt‖ := norm_nonneg _
  have hslt : ‖q.sqrt‖ ^ 2 < 1 := by
    rw [sqrt_norm_sq]
    exact hq
  nlinarith

/-- Formula (6.5.2) on the whole disk via the square-root bridge. -/
private theorem part01_bridge (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_5_1.part01LiteralStatement q := by
  have hs : ‖q.sqrt‖ < 1 := sqrt_lt_one q hq
  have hp := part01_sq q.sqrt hs
  rwa [sqrt_sq] at hp

/-! ## H. Odd part (formula 6.5.3 / part02) -/

private theorem negOne_pow_even (n : ℕ) : (-1 : ℂ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

private theorem negOne_pow_odd (n : ℕ) : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

/-- The odd-pair `aMono q m - aMono (-q) m`. -/
private noncomputable def aMinusPair (q : ℂ) (m : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (aMono q m - aMono (-q) m)

/-- The odd-pair `bMono q m - bMono (-q) m`. -/
private noncomputable def bMinusPair (q : ℂ) (m : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (bMono q m - bMono (-q) m)

private theorem aMinusPair_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (aMinusPair q) := by
  have hqA := aMono_summable q hq
  have hnA := aMono_summable (-q) (by simpa using hq)
  have hs : Summable (fun i : ℕ => aMono q i - aMono (-q) i) :=
    hqA.sub hnA
  convert hs.mul_left (1 / 2 : ℂ) <;> (try rfl)

private theorem bMinusPair_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (bMinusPair q) := by
  have hqB := bMono_summable q hq
  have hnB := bMono_summable (-q) (by simpa using hq)
  have hs : Summable (fun i : ℕ => bMono q i - bMono (-q) i) :=
    hqB.sub hnB
  convert hs.mul_left (1 / 2 : ℂ) <;> (try rfl)

private theorem aMinusPair_even (q : ℂ) (n : ℕ) :
    aMinusPair q (2 * n) =
      q ^ ((2 * n) * (6 * (2 * n) + 1) + (4 * (2 * n) + 1)) := by
  unfold aMinusPair
  rw [aMono_neg]
  unfold aMono
  rw [negOne_pow_even]
  ring

private theorem aMinusPair_odd (q : ℂ) (n : ℕ) :
    aMinusPair q (2 * n + 1) = -q ^ ((2 * n + 1) * (6 * (2 * n + 1) + 1)) := by
  unfold aMinusPair
  rw [aMono_neg]
  unfold aMono
  rw [negOne_pow_odd]
  ring

private theorem bMinusPair_even (q : ℂ) (n : ℕ) :
    bMinusPair q (2 * n) =
      q ^ ((2 * (2 * n) + 1) * (3 * (2 * n) + 2) + (4 * (2 * n) + 3)) := by
  unfold bMinusPair
  rw [bMono_neg]
  unfold bMono
  rw [negOne_pow_even]
  ring

private theorem bMinusPair_odd (q : ℂ) (n : ℕ) :
    bMinusPair q (2 * n + 1) = -q ^ ((2 * (2 * n + 1) + 1) * (3 * (2 * n + 1) + 2)) := by
  unfold bMinusPair
  rw [bMono_neg]
  unfold bMono
  rw [negOne_pow_odd]
  ring

/-- Normalized even/odd forms of the `a`-odd pair. -/
private theorem aMinus_even_norm (q : ℂ) (n : ℕ) :
    aMinusPair q (2 * n) = q ^ (24 * n ^ 2 + 10 * n + 1) := by
  rw [aMinusPair_even]
  congr 1
  ring

private theorem aMinus_odd_norm (q : ℂ) (n : ℕ) :
    aMinusPair q (2 * n + 1) = -q ^ (24 * n ^ 2 + 26 * n + 7) := by
  rw [aMinusPair_odd]
  rw [show (2 * n + 1) * (6 * (2 * n + 1) + 1) = 24 * n ^ 2 + 26 * n + 7 by ring]

/-- Normalized even/odd forms of the `b`-odd pair. -/
private theorem bMinus_even_norm (q : ℂ) (n : ℕ) :
    bMinusPair q (2 * n) = q ^ (24 * n ^ 2 + 22 * n + 5) := by
  rw [bMinusPair_even]
  congr 1
  ring

private theorem bMinus_odd_norm (q : ℂ) (n : ℕ) :
    bMinusPair q (2 * n + 1) = -q ^ (24 * n ^ 2 + 38 * n + 15) := by
  rw [bMinusPair_odd]
  rw [show (2 * (2 * n + 1) + 1) * (3 * (2 * n + 1) + 2) = 24 * n ^ 2 + 38 * n + 15 by ring]

/-- Odd part of the first `H`-decomposition sum. -/
private theorem aSeries_odd_part (q : ℂ) (hq : ‖q‖ < 1) :
    (aSeries q - aSeries (-q)) / 2 =
      (∑' n : ℕ, q ^ (24 * n ^ 2 + 10 * n + 1)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 26 * n + 7) := by
  have hqA := aMono_summable q hq
  have hnA := aMono_summable (-q) (by simpa using hq)
  have hp := aMinusPair_summable q hq
  have hfg : Summable (fun m : ℕ => aMono q m - aMono (-q) m) := hqA.sub hnA
  have hhalf :
      tsum (fun m : ℕ => (1 / 2 : ℂ) * (aMono q m - aMono (-q) m)) =
        (1 / 2 : ℂ) * tsum (fun m : ℕ => aMono q m - aMono (-q) m) :=
    hfg.tsum_mul_left (1 / 2 : ℂ)
  have he : Summable (fun n : ℕ => aMinusPair q (2 * n)) :=
    hp.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => aMinusPair q (2 * n + 1)) :=
    hp.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd he ho
  calc
    (aSeries q - aSeries (-q)) / 2 =
        (1 / 2 : ℂ) * (aSeries q - aSeries (-q)) := by
      ring
    _ = (1 / 2 : ℂ) * (tsum (aMono q) - tsum (aMono (-q))) := by
      change (1 / 2 : ℂ) * (tsum (fun m : ℕ => aMono q m) -
        tsum (fun m : ℕ => aMono (-q) m)) =
        (1 / 2 : ℂ) * (tsum (fun m : ℕ => aMono q m) -
          tsum (fun m : ℕ => aMono (-q) m))
      rfl
    _ = (1 / 2 : ℂ) * tsum (fun m : ℕ => aMono q m - aMono (-q) m) := by
      rw [show tsum (aMono q) - tsum (aMono (-q)) =
        tsum (fun m : ℕ => aMono q m - aMono (-q) m)
        from (hqA.tsum_sub hnA).symm]
    _ = ∑' m : ℕ, aMinusPair q m := by
      rw [hhalf.symm]
      apply tsum_congr
      intro m
      rfl
    _ = (∑' n : ℕ, aMinusPair q (2 * n)) + (∑' n : ℕ, aMinusPair q (2 * n + 1)) :=
      hsplit.symm
    _ = (∑' n : ℕ, q ^ (24 * n ^ 2 + 10 * n + 1)) +
        (∑' n : ℕ, -q ^ (24 * n ^ 2 + 26 * n + 7)) := by
      congr 1
      · exact tsum_congr (aMinus_even_norm q)
      · exact tsum_congr (aMinus_odd_norm q)
    _ = (∑' n : ℕ, q ^ (24 * n ^ 2 + 10 * n + 1)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 26 * n + 7) := by
      rw [tsum_neg]
      ring

/-- Odd part of the second `H`-decomposition sum. -/
private theorem bSeries_odd_part (q : ℂ) (hq : ‖q‖ < 1) :
    (bSeries q - bSeries (-q)) / 2 =
      (∑' n : ℕ, q ^ (24 * n ^ 2 + 22 * n + 5)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 38 * n + 15) := by
  have hqB := bMono_summable q hq
  have hnB := bMono_summable (-q) (by simpa using hq)
  have hp := bMinusPair_summable q hq
  have hfg : Summable (fun m : ℕ => bMono q m - bMono (-q) m) := hqB.sub hnB
  have hhalf :
      tsum (fun m : ℕ => (1 / 2 : ℂ) * (bMono q m - bMono (-q) m)) =
        (1 / 2 : ℂ) * tsum (fun m : ℕ => bMono q m - bMono (-q) m) :=
    hfg.tsum_mul_left (1 / 2 : ℂ)
  have he : Summable (fun n : ℕ => bMinusPair q (2 * n)) :=
    hp.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => bMinusPair q (2 * n + 1)) :=
    hp.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd he ho
  calc
    (bSeries q - bSeries (-q)) / 2 =
        (1 / 2 : ℂ) * (bSeries q - bSeries (-q)) := by
      ring
    _ = (1 / 2 : ℂ) * (tsum (bMono q) - tsum (bMono (-q))) := by
      change (1 / 2 : ℂ) * (tsum (fun m : ℕ => bMono q m) -
        tsum (fun m : ℕ => bMono (-q) m)) =
        (1 / 2 : ℂ) * (tsum (fun m : ℕ => bMono q m) -
          tsum (fun m : ℕ => bMono (-q) m))
      rfl
    _ = (1 / 2 : ℂ) * tsum (fun m : ℕ => bMono q m - bMono (-q) m) := by
      rw [show tsum (bMono q) - tsum (bMono (-q)) =
        tsum (fun m : ℕ => bMono q m - bMono (-q) m)
        from (hqB.tsum_sub hnB).symm]
    _ = ∑' m : ℕ, bMinusPair q m := by
      rw [hhalf.symm]
      apply tsum_congr
      intro m
      rfl
    _ = (∑' n : ℕ, bMinusPair q (2 * n)) + (∑' n : ℕ, bMinusPair q (2 * n + 1)) :=
      hsplit.symm
    _ = (∑' n : ℕ, q ^ (24 * n ^ 2 + 22 * n + 5)) +
        (∑' n : ℕ, -q ^ (24 * n ^ 2 + 38 * n + 15)) := by
      congr 1
      · exact tsum_congr (bMinus_even_norm q)
      · exact tsum_congr (bMinus_odd_norm q)
    _ = (∑' n : ℕ, q ^ (24 * n ^ 2 + 22 * n + 5)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 38 * n + 15) := by
      rw [tsum_neg]
      ring

/-- Summability of the four odd power streams. -/
private theorem oa0_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (24 * n ^ 2 + 10 * n + 1)) := by
  have hs := aMinusPair_summable q hq
  have he : Summable (fun n : ℕ => aMinusPair q (2 * n)) :=
    hs.comp_injective (fun a b h => by omega)
  exact he.congr (fun n => aMinus_even_norm q n)

private theorem oa1_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (24 * n ^ 2 + 26 * n + 7)) := by
  have hs := aMinusPair_summable q hq
  have ho : Summable (fun n : ℕ => aMinusPair q (2 * n + 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hneg := ho.mul_left (-1 : ℂ)
  apply hneg.congr
  intro n
  rw [aMinus_odd_norm]
  ring

private theorem ob0_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (24 * n ^ 2 + 22 * n + 5)) := by
  have hs := bMinusPair_summable q hq
  have he : Summable (fun n : ℕ => bMinusPair q (2 * n)) :=
    hs.comp_injective (fun a b h => by omega)
  exact he.congr (fun n => bMinus_even_norm q n)

private theorem ob1_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (24 * n ^ 2 + 38 * n + 15)) := by
  have hs := bMinusPair_summable q hq
  have ho : Summable (fun n : ℕ => bMinusPair q (2 * n + 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hneg := ho.mul_left (-1 : ℂ)
  apply hneg.congr
  intro n
  rw [bMinus_odd_norm]
  ring

/-- `q * thirdRightTerm (q²) n` as a difference of two powers. -/
private theorem thirdRight_sq_scaled_term (q : ℂ) (n : ℕ) :
    q * Entry_6_5_1.thirdRightTerm (q ^ 2) n =
      q ^ (24 * n ^ 2 + 10 * n + 1) -
        q ^ (24 * n ^ 2 + 38 * n + 15) := by
  unfold Entry_6_5_1.thirdRightTerm
  rw [sq_pow, sq_pow]
  rw [show 2 * (12 * n ^ 2 + 5 * n) = 24 * n ^ 2 + 10 * n by ring]
  rw [show 2 * (14 * n + 7) = 28 * n + 14 by ring]
  calc
    q * (q ^ (24 * n ^ 2 + 10 * n) * (1 - q ^ (28 * n + 14))) =
        q ^ (24 * n ^ 2 + 10 * n + 1) * (1 - q ^ (28 * n + 14)) := by
      rw [← mul_assoc, ← pow_succ']
    _ = q ^ (24 * n ^ 2 + 10 * n + 1) -
        q ^ (24 * n ^ 2 + 10 * n + 1) * q ^ (28 * n + 14) := by
      rw [mul_sub_left_distrib, mul_one]
    _ = q ^ (24 * n ^ 2 + 10 * n + 1) -
        q ^ ((24 * n ^ 2 + 10 * n + 1) + (28 * n + 14)) := by
      congr 1
      exact (pow_add q (24 * n ^ 2 + 10 * n + 1) (28 * n + 14)).symm
    _ = q ^ (24 * n ^ 2 + 10 * n + 1) -
        q ^ (24 * n ^ 2 + 38 * n + 15) := by
      rw [show (24 * n ^ 2 + 10 * n + 1) + (28 * n + 14) =
        24 * n ^ 2 + 38 * n + 15 by omega]

/-- `q^5 * fourthRightTerm (q²) n` as a difference of two powers. -/
private theorem fourthRight_sq_scaled_term (q : ℂ) (n : ℕ) :
    q ^ 5 * Entry_6_5_1.fourthRightTerm (q ^ 2) n =
      q ^ (24 * n ^ 2 + 22 * n + 5) -
        q ^ (24 * n ^ 2 + 26 * n + 7) := by
  unfold Entry_6_5_1.fourthRightTerm
  rw [sq_pow, sq_pow]
  rw [show 2 * (12 * n ^ 2 + 11 * n) = 24 * n ^ 2 + 22 * n by ring]
  rw [show 2 * (2 * n + 1) = 4 * n + 2 by ring]
  calc
    q ^ 5 * (q ^ (24 * n ^ 2 + 22 * n) * (1 - q ^ (4 * n + 2))) =
        q ^ (5 + (24 * n ^ 2 + 22 * n)) * (1 - q ^ (4 * n + 2)) := by
      rw [← mul_assoc, ← pow_add]
    _ = q ^ (5 + (24 * n ^ 2 + 22 * n)) -
        q ^ (5 + (24 * n ^ 2 + 22 * n)) * q ^ (4 * n + 2) := by
      rw [mul_sub_left_distrib, mul_one]
    _ = q ^ (5 + (24 * n ^ 2 + 22 * n)) -
        q ^ ((5 + (24 * n ^ 2 + 22 * n)) + (4 * n + 2)) := by
      congr 1
      exact (pow_add q (5 + (24 * n ^ 2 + 22 * n)) (4 * n + 2)).symm
    _ = q ^ (24 * n ^ 2 + 22 * n + 5) -
        q ^ (24 * n ^ 2 + 26 * n + 7) := by
      rw [show 5 + (24 * n ^ 2 + 22 * n) = 24 * n ^ 2 + 22 * n + 5 by omega]
      rw [show 24 * n ^ 2 + 22 * n + 5 + (4 * n + 2) =
        24 * n ^ 2 + 26 * n + 7 by omega]

/-- Scaled series versions of the third/fourth right terms at `q²`. -/
private theorem thirdRightSeries_sq_scaled (q : ℂ) (hq : ‖q‖ < 1) :
    q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) =
      (∑' n : ℕ, q ^ (24 * n ^ 2 + 10 * n + 1)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 38 * n + 15) := by
  have h0 := oa0_summable q hq
  have h1 := ob1_summable q hq
  calc
    q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) =
        ∑' n : ℕ, q * Entry_6_5_1.thirdRightTerm (q ^ 2) n := by
      rw [tsum_mul_left]
    _ = ∑' n : ℕ,
        (q ^ (24 * n ^ 2 + 10 * n + 1) - q ^ (24 * n ^ 2 + 38 * n + 15)) :=
      tsum_congr (thirdRight_sq_scaled_term q)
    _ = _ := h0.tsum_sub h1

private theorem fourthRightSeries_sq_scaled (q : ℂ) (hq : ‖q‖ < 1) :
    q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) =
      (∑' n : ℕ, q ^ (24 * n ^ 2 + 22 * n + 5)) -
        ∑' n : ℕ, q ^ (24 * n ^ 2 + 26 * n + 7) := by
  have h0 := ob0_summable q hq
  have h1 := oa1_summable q hq
  calc
    q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) =
        ∑' n : ℕ, q ^ 5 * Entry_6_5_1.fourthRightTerm (q ^ 2) n := by
      rw [tsum_mul_left]
    _ = ∑' n : ℕ,
        (q ^ (24 * n ^ 2 + 22 * n + 5) - q ^ (24 * n ^ 2 + 26 * n + 7)) :=
      tsum_congr (fourthRight_sq_scaled_term q)
    _ = _ := h0.tsum_sub h1

/-- Combine the two odd parts into the third/fourth right series at `q²`. -/
private theorem odd_right_recombine (q : ℂ) (hq : ‖q‖ < 1) :
    (aSeries q - aSeries (-q)) / 2 +
        (bSeries q - bSeries (-q)) / 2 =
      q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) +
        q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) := by
  rw [aSeries_odd_part q hq, bSeries_odd_part q hq]
  rw [thirdRightSeries_sq_scaled q hq, fourthRightSeries_sq_scaled q hq]
  ring

/-- The odd part of `H` equals the third/fourth right-side series at `q²`. -/
private theorem h_odd_right (q : ℂ) (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) * (hSeries q - hSeries (-q)) =
      q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) +
        q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) := by
  have h1 : hSeries q = aSeries q + bSeries q := h_eq_two_partialThetaSeries q hq
  have h2 : hSeries (-q) = aSeries (-q) + bSeries (-q) :=
    h_eq_two_partialThetaSeries (-q) (by simpa using hq)
  calc
    (1 / 2 : ℂ) * (hSeries q - hSeries (-q)) =
        (aSeries q - aSeries (-q)) / 2 + (bSeries q - bSeries (-q)) / 2 := by
      rw [h1, h2]
      ring
    _ = q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) +
        q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) :=
      odd_right_recombine q hq

/-- Formula (6.5.3) at `q = 0`. -/
private theorem secondLeftSeries_zero :
    (∑' n : ℕ, Entry_6_5_1.secondLeftTerm 0 n) = 1 := by
  calc
    (∑' n : ℕ, Entry_6_5_1.secondLeftTerm 0 n) = Entry_6_5_1.secondLeftTerm 0 0 := by
      apply tsum_eq_single 0
      intro n hn
      simp [Entry_6_5_1.secondLeftTerm, hn]
    _ = 1 := by
      simp [Entry_6_5_1.secondLeftTerm, Upstream.finiteQPoch]

private theorem thirdRightSeries_zero :
    (∑' n : ℕ, Entry_6_5_1.thirdRightTerm 0 n) = 1 := by
  calc
    (∑' n : ℕ, Entry_6_5_1.thirdRightTerm 0 n) = Entry_6_5_1.thirdRightTerm 0 0 := by
      apply tsum_eq_single 0
      intro n hn
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hexp : 0 < 12 * n ^ 2 + 5 * n := by omega
      rw [Entry_6_5_1.thirdRightTerm, zero_pow (Nat.ne_of_gt hexp)]
      simp
    _ = 1 := by
      simp [Entry_6_5_1.thirdRightTerm]

private theorem part02_zero : Entry_6_5_1.part02LiteralStatement 0 := by
  unfold Entry_6_5_1.part02LiteralStatement
  rw [secondLeftSeries_zero, thirdRightSeries_zero]
  simp

/-- Formula (6.5.3) at `q²`, dividing by `q` when `q ≠ 0`. -/
private theorem part02_sq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_5_1.part02LiteralStatement (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    simpa using part02_zero
  · unfold Entry_6_5_1.part02LiteralStatement
    apply mul_left_cancel₀ hq0
    calc
      q * (∑' n : ℕ, Entry_6_5_1.secondLeftTerm (q ^ 2) n) =
          (1 / 2 : ℂ) * (hSeries q - hSeries (-q)) :=
        q_mul_secondLeftSeries_q2_eq_odd_h q hq
      _ = q * (∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) +
          q ^ 5 * (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n) :=
        h_odd_right q hq
      _ = q *
          ((∑' n : ℕ, Entry_6_5_1.thirdRightTerm (q ^ 2) n) +
            (q ^ 2) ^ 2 *
              (∑' n : ℕ, Entry_6_5_1.fourthRightTerm (q ^ 2) n)) := by
        ring

/-- Formula (6.5.3) on the whole disk via the square-root bridge. -/
private theorem part02_bridge (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_5_1.part02LiteralStatement q := by
  have hs : ‖q.sqrt‖ < 1 := sqrt_lt_one q hq
  have hp := part02_sq q.sqrt hs
  rwa [sqrt_sq] at hp

/-- The paired source formulas (6.5.2)--(6.5.3), Andrews--Berndt Part II,
printed pp. 134--136 / one-based PDF pp. 142--144. The common `a = ±I`
specialization of Entry 6.3.2 is separated into even and odd powers; a complex
square root then gives both identities on the whole open disk. Registering
the conjunction preserves the source's single item containing two formulas. -/
theorem entry (q : ℂ) (hq : printedDomain q) :
    part01LiteralStatement q ∧ part02LiteralStatement q :=
  ⟨part01_bridge q hq, part02_bridge q hq⟩

end

end RNotes.PartII.Chapter06.Entry_6_5_1


