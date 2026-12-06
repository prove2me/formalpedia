-- Prove2me | Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2
-- name    : RNotes_PartII_Chapter01_Entry_1_7_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:16:33.841487+00:00
-- url     : https://prove2.me/theorems/b4af5db3-9b2b-517a-8155-0d7b5ba94d82
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_2
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 84 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_2 of the rnote repository at 163a232e.

import Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1
import Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.2

Entry 1.7.2, printed page 30 and notebook page 5, states under `|b|<1`

    sum n>=0 (-1)^n (-q;q)_n (-a*q/b;q)_n b^n /
        (a*q;q^2)_(n+1)
      =
    sum n>=0 (-1)^n (-a*q/b;q)_n b^n q^(n(n+1)/2) /
        (-b;q)_(n+1).

There are two defects in the printed domain.  It includes `b=0`, where
`-a*q/b` is not ordinary complex notation, and it places no restriction on
the left denominator `(a*q;q^2)_(n+1)`.  For example `q=1/2, a=2` makes
the first such denominator zero.

The source applies two Heine transformations and then the Rogers--Fine
identity.  We separate these stages.  The primary theorem below is the
denominator-safe Rogers--Fine stage, with

    b^n (-a*q/b;q)_n = product k<n, (b+a*q^(k+1))

used as the polynomial continuation at `b=0`.  Its proof specializes the
elementary homogeneous Rogers--Fine theorem and reconstructs the source's
even/odd split.  At `b=0` the two continued summands agree term by term.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_2

open RNotes
open Filter
open scoped BigOperators Topology

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def sourceDomain (b q : ℂ) : Prop :=
  chapterDomain q ∧ ‖b‖ < 1

/-- Regularity missing from the original left denominator. -/
def LeftDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) ≠ 0

noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-q) q n *
      RNotes.Upstream.finiteQPoch (-a * q / b) q n * b ^ n /
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1)

noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

/-- The intermediate series obtained in the book after the two Heine
transformations. -/
noncomputable def literalIntermediateTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a * q / b) (q ^ 2) n *
      (-b * q) ^ n /
    RNotes.Upstream.finiteQPoch (-b) (q ^ 2) (n + 1)

noncomputable def literalIntermediateSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalIntermediateTerm a b q n

noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (-a * q / b) q n * b ^ n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-b) q (n + 1)

noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

noncomputable def literalStatement (a b q : ℂ) : Prop :=
  literalLeftSeries a b q = literalRightSeries a b q

/-- The polynomial continuation of the intermediate summand. -/
noncomputable def continuedIntermediateTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch b (a * q) (q ^ 2) n * (-q) ^ n /
    RNotes.Upstream.finiteQPoch (-b) (q ^ 2) (n + 1)

noncomputable def continuedIntermediateSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedIntermediateTerm a b q n

/-- The polynomial continuation of the right summand printed by the
source. -/
noncomputable def continuedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Entry_1_3_2.scaledFinitePoch b (a * q) q n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-b) q (n + 1)

noncomputable def continuedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a b q n

/-- The denominator-safe Rogers--Fine content of Entry 1.7.2. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  continuedIntermediateSeries a b q = continuedRightSeries a b q

/-- The printed domain includes the quotient-singular point `b=0`. -/
theorem sourceDomain_includes_zero_quotient (q : ℂ)
    (hq : chapterDomain q) : sourceDomain 0 q := by
  exact ⟨hq, by simp⟩

/-- The printed domain also permits a zero left denominator at its first
term. -/
theorem printedDomain_not_leftDenominatorAdmissible :
    ∃ a b q : ℂ,
      sourceDomain b q ∧ ¬ LeftDenominatorAdmissible a q := by
  refine ⟨2, 0, (1 / 2 : ℂ), ?_, ?_⟩
  · constructor <;> norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h 0
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-- Under the source hypotheses, every finite denominator involving `-b`
is regular. -/
theorem negB_denominatorAdmissible_of_source (b q : ℂ)
    (hsource : sourceDomain b q) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch (-b) q n ≠ 0 :=
  Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-b) q (by simpa using hsource.2) hsource.1

/-- At zero scale the homogeneous product is a monomial with triangular
q-exponent. -/
theorem scaledFinitePoch_zero_left (c q : ℂ) (n : ℕ) :
    Entry_1_3_2.scaledFinitePoch 0 c q n =
      c ^ n * q ^ (RNotesQseries.triangular n - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Entry_1_3_2.scaledFinitePoch_succ, ih, pow_succ]
      have hnle : n ≤ RNotesQseries.triangular n := by
        cases n with
        | zero => simp
        | succ n =>
            rw [RNotesQseries.triangular_succ]
            omega
      have htri :
          RNotesQseries.triangular (n + 1) - (n + 1) =
            (RNotesQseries.triangular n - n) + n := by
        rw [RNotesQseries.triangular_succ]
        omega
      rw [htri, pow_add]
      ring

/-- Away from `b=0`, the continued intermediate term is the literal one. -/
theorem literalIntermediateTerm_eq_continued (a b q : ℂ)
    (hb0 : b ≠ 0) (n : ℕ) :
    literalIntermediateTerm a b q n =
      continuedIntermediateTerm a b q n := by
  rw [literalIntermediateTerm, continuedIntermediateTerm]
  have hscaled := Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
    b (a * q) (q ^ 2) hb0 n
  rw [← hscaled, mul_pow]
  ring

/-- Away from `b=0`, the continued right term is the source term. -/
theorem literalRightTerm_eq_continued (a b q : ℂ)
    (hb0 : b ≠ 0) (n : ℕ) :
    literalRightTerm a b q n = continuedRightTerm a b q n := by
  rw [literalRightTerm, continuedRightTerm,
    ← Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (a * q) q hb0 n]
  ring

/-- At `b=0`, the two continued summands coincide term by term. -/
theorem continuedIntermediateTerm_zero_eq_right (a q : ℂ) (n : ℕ) :
    continuedIntermediateTerm a 0 q n = continuedRightTerm a 0 q n := by
  rw [continuedIntermediateTerm, continuedRightTerm,
    scaledFinitePoch_zero_left, scaledFinitePoch_zero_left]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have hnle : n ≤ RNotesQseries.triangular n := by
    cases n with
    | zero => simp
    | succ n =>
        rw [RNotesQseries.triangular_succ]
        omega
  have htri :
      RNotesQseries.triangular n =
        n + (RNotesQseries.triangular n - n) := by
    omega
  have hexp :
      n + 2 * (RNotesQseries.triangular n - n) + n =
        n + (RNotesQseries.triangular n - n) +
          RNotesQseries.triangular n := by
    omega
  have hneg : (-q) ^ n = (-1 : ℂ) ^ n * q ^ n := by
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow]
  have hsq : (q ^ 2) ^ (RNotesQseries.triangular n - n) =
      q ^ (2 * (RNotesQseries.triangular n - n)) := by
    rw [← pow_mul]
  rw [hneg, hsq, mul_pow]
  calc
    a ^ n * q ^ n *
          q ^ (2 * (RNotesQseries.triangular n - n)) *
          ((-1) ^ n * q ^ n) =
        (-1) ^ n * a ^ n *
          q ^ (n + 2 * (RNotesQseries.triangular n - n) + n) := by
      rw [pow_add, pow_add]
      ring
    _ = (-1) ^ n * a ^ n *
          q ^ (n + (RNotesQseries.triangular n - n) +
            RNotesQseries.triangular n) := by
      rw [hexp]
    _ = (-1) ^ n *
          (a ^ n * q ^ n *
            q ^ (RNotesQseries.triangular n - n)) *
          q ^ RNotesQseries.triangular n := by
      rw [pow_add, pow_add]
      ring

/-! ## Convergence and parity infrastructure -/

theorem continuedRightTerm_summable (a b q : ℂ)
    (hsource : sourceDomain b q) :
    Summable (continuedRightTerm a b q) := by
  have hbinf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-b) q (by simpa using hsource.2) hsource.1
  obtain ⟨D, hD⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b) q hsource.1 hbinf
  let K : ℝ := ‖b‖ + ‖a * q‖
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hsource.1).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hscaled := Entry_1_3_2.norm_scaledFinitePoch_le_general
    b (a * q) q hsource.1 n
  have hden := hD (n + 1)
  simp only [continuedRightTerm, div_eq_mul_inv, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  have hcoeff :
      ‖Entry_1_3_2.scaledFinitePoch b (a * q) q n‖ *
          ‖(RNotes.Upstream.finiteQPoch (-b) q (n + 1))⁻¹‖ ≤
        K ^ n * D := by
    exact mul_le_mul hscaled hden (norm_nonneg _) (pow_nonneg hK0 n)
  calc
    ‖Entry_1_3_2.scaledFinitePoch b (a * q) q n‖ *
          ‖q‖ ^ RNotesQseries.triangular n *
          ‖(RNotes.Upstream.finiteQPoch (-b) q (n + 1))⁻¹‖ =
        (‖Entry_1_3_2.scaledFinitePoch b (a * q) q n‖ *
          ‖(RNotes.Upstream.finiteQPoch (-b) q (n + 1))⁻¹‖) *
            ‖q‖ ^ RNotesQseries.triangular n := by ring
    _ ≤ (K ^ n * D) *
          ‖q‖ ^ RNotesQseries.triangular n := by
      gcongr
    _ = D * (K ^ n *
          ‖q‖ ^ RNotesQseries.triangular n) := by ring

/-- Finite q-Pochhammer products split into their even and odd factors. -/
theorem finiteQPoch_even_odd (x q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x q (2 * n) =
      RNotes.Upstream.finiteQPoch x (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (x * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have heven : q ^ (2 * n) = (q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, pow_one, ← pow_mul]
        ring
      calc
        RNotes.Upstream.finiteQPoch x q (2 * (n + 1)) =
            RNotes.Upstream.finiteQPoch x q (2 * n) *
              (1 - x * q ^ (2 * n)) *
              (1 - x * q ^ (2 * n + 1)) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            RNotes.Upstream.finiteQPoch_succ,
            RNotes.Upstream.finiteQPoch_succ]
        _ = (RNotes.Upstream.finiteQPoch x (q ^ 2) n *
                (1 - x * (q ^ 2) ^ n)) *
              (RNotes.Upstream.finiteQPoch (x * q) (q ^ 2) n *
                (1 - (x * q) * (q ^ 2) ^ n)) := by
          rw [ih, heven, hodd]
          ring
        _ = RNotes.Upstream.finiteQPoch x (q ^ 2) (n + 1) *
              RNotes.Upstream.finiteQPoch (x * q) (q ^ 2) (n + 1) := by
          rw [RNotes.Upstream.finiteQPoch_succ,
            RNotes.Upstream.finiteQPoch_succ]

theorem finiteQPoch_odd (x q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x q (2 * n + 1) =
      RNotes.Upstream.finiteQPoch x (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (x * q) (q ^ 2) n *
          (1 - x * (q ^ 2) ^ n) := by
  rw [RNotes.Upstream.finiteQPoch_succ, finiteQPoch_even_odd]
  rw [show q ^ (2 * n) = (q ^ 2) ^ n by rw [← pow_mul]]

theorem finiteQPoch_negB_succ_shift (b q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-b) (q ^ 2) (n + 1) =
      (1 + b) *
        RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n := by
  have h := finiteQPoch_parameter_shift (-b) (q ^ 2) n
  rw [RNotes.Upstream.finiteQPoch_succ]
  calc
    RNotes.Upstream.finiteQPoch (-b) (q ^ 2) n *
          (1 - -b * (q ^ 2) ^ n) =
        (1 - -b * (q ^ 2) ^ n) *
          RNotes.Upstream.finiteQPoch (-b) (q ^ 2) n := by ring
    _ = (1 - -b) *
          RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n := h.symm
    _ = (1 + b) *
          RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n := by ring

theorem one_add_ne_zero_of_norm_lt_one (z : ℂ) (hz : ‖z‖ < 1) :
    1 + z ≠ 0 := by
  intro h
  have hz1 : z = -1 := by linear_combination h
  rw [hz1, norm_neg, norm_one] at hz
  exact (lt_irrefl 1) hz

theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem rogersFineDenominatorAdmissible (b q : ℂ)
    (hsource : sourceDomain b q) :
    RogersFine.DenominatorAdmissible (-b * q ^ 2) (q ^ 2) := by
  intro n
  apply Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · rw [norm_mul, norm_neg, norm_pow]
    have hq2le : ‖q‖ ^ 2 ≤ 1 :=
      (pow_le_one₀ (norm_nonneg q) hsource.1.le)
    calc
      ‖b‖ * ‖q‖ ^ 2 ≤ ‖b‖ * 1 := by gcongr
      _ < 1 := by simpa using hsource.2
  · exact norm_sq_lt_one q hsource.1

/-! ## Specialization of the elementary Rogers--Fine theorem -/

noncomputable def rfA (a b q : ℂ) : ℂ := -a * q / b
noncomputable def rfB (b q : ℂ) : ℂ := -b * q ^ 2
noncomputable def rfT (b q : ℂ) : ℂ := -b * q

theorem rf_sourceDomain (b q : ℂ) (hsource : sourceDomain b q) :
    RogersFine.sourceDomain (q ^ 2) (rfT b q) := by
  constructor
  · exact norm_sq_lt_one q hsource.1
  · rw [rfT, norm_mul, norm_neg]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hsource.2 hsource.1.le

theorem triangular_even (n : ℕ) :
    RNotesQseries.triangular (2 * n) = 2 * n ^ 2 + n := by
  have h := RNotesQseries.two_mul_triangular (2 * n)
  rw [show (2 * n) * (2 * n + 1) = 2 * (2 * n ^ 2 + n) by ring] at h
  omega

theorem triangular_odd (n : ℕ) :
    RNotesQseries.triangular (2 * n + 1) =
      2 * n ^ 2 + 3 * n + 1 := by
  rw [RNotesQseries.triangular_succ, triangular_even]
  omega

/-- Pairing consecutive source terms produces the linear factor occurring
in Rogers--Fine. -/
theorem literalRightPair (a b q : ℂ) (hsource : sourceDomain b q)
    (hb0 : b ≠ 0) (n : ℕ) :
    literalRightTerm a b q (2 * n) +
        literalRightTerm a b q (2 * n + 1) =
      RNotes.Upstream.finiteQPoch (-a * q / b) q (2 * n) *
        b ^ (2 * n) * q ^ (2 * n ^ 2 + n) *
        (1 - a * q ^ (4 * n + 2)) /
          RNotes.Upstream.finiteQPoch (-b) q (2 * n + 2) := by
  have hden := negB_denominatorAdmissible_of_source b q hsource
  have hdenOdd := hden (2 * n + 1)
  have hdenNext := hden (2 * n + 2)
  have hfactor : 1 + b * q ^ (2 * n + 1) ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch (-b) q hden (2 * n + 1)
  unfold literalRightTerm
  rw [triangular_even, triangular_odd,
    RNotes.Upstream.finiteQPoch_succ (-a * q / b) q (2 * n),
    RNotes.Upstream.finiteQPoch_succ (-b) q (2 * n + 1),
    pow_succ (-1 : ℂ) (2 * n), pow_succ b (2 * n)]
  have hqodd :
      q ^ (2 * n ^ 2 + 3 * n + 1) =
        q ^ (2 * n ^ 2 + n) * q ^ (2 * n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hqlinear :
      q ^ (4 * n + 2) = q ^ (2 * n + 1) * q ^ (2 * n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hqodd, hqlinear]
  rw [show (-1 : ℂ) ^ (2 * n) = 1 by simp]
  field_simp [hb0, hdenOdd, hdenNext, hfactor]
  ring

theorem rf_second_parameter (a b q : ℂ) (hb0 : b ≠ 0) :
    rfA a b q * rfT b q * (q ^ 2) / rfB b q =
      -a * q ^ 2 / b := by
  unfold rfA rfT rfB
  field_simp [hb0]

theorem rf_parameter_times_q (a b q : ℂ) :
    rfA a b q * q = -a * q ^ 2 / b := by
  unfold rfA
  ring

theorem rf_product_parameter (b q : ℂ) :
    rfB b q * rfT b q = b ^ 2 * q ^ 3 := by
  unfold rfB rfT
  ring

theorem rf_linear_parameter (a b q : ℂ) (hb0 : b ≠ 0) :
    rfA a b q * rfT b q = a * q ^ 2 := by
  unfold rfA rfT
  field_simp [hb0]

/-- One specialized Rogers--Fine summand is exactly the paired even/odd
source summand after extraction of the two initial denominator factors. -/
theorem rfRightTerm_eq_pair (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) (n : ℕ) :
    RogersFine.literalRightTerm
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) n =
      (1 + b) * (1 + b * q) *
        (literalRightTerm a b q (2 * n) +
          literalRightTerm a b q (2 * n + 1)) := by
  rw [literalRightPair a b q hsource hb0 n]
  unfold RogersFine.literalRightTerm
  rw [rf_second_parameter a b q hb0,
    rf_product_parameter, rf_linear_parameter a b q hb0]
  change
    RNotes.Upstream.finiteQPoch (-a * q / b) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-a * q ^ 2 / b) (q ^ 2) n *
          (b ^ 2 * q ^ 3) ^ n * (q ^ 2) ^ (n * (n - 1)) *
          (1 - a * q ^ 2 * (q ^ 2) ^ (2 * n)) /
        (RNotes.Upstream.finiteQPoch (rfB b q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (rfT b q * q ^ 2) (q ^ 2) n) = _
  rw [finiteQPoch_even_odd (-a * q / b) q n]
  rw [show (-a * q / b) * q = -a * q ^ 2 / b by ring]
  rw [show 2 * n + 2 = 2 * (n + 1) by omega,
    finiteQPoch_even_odd (-b) q (n + 1)]
  rw [finiteQPoch_negB_succ_shift b q n]
  have hshiftq := finiteQPoch_negB_succ_shift (b * q) q n
  have hshiftq' :
      RNotes.Upstream.finiteQPoch (-b * q) (q ^ 2) (n + 1) =
        (1 + b * q) *
          RNotes.Upstream.finiteQPoch (-b * q ^ 3) (q ^ 2) n := by
    convert hshiftq using 1 <;> (try rfl) <;> ring
  rw [hshiftq']
  simp only [rfB, rfT]
  have hB := rogersFineDenominatorAdmissible b q hsource n
  have hTQ :
      RNotes.Upstream.finiteQPoch
        (rfT b q * q ^ 2) (q ^ 2) n ≠ 0 := by
    apply Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    · unfold rfT
      rw [norm_mul, norm_mul, norm_neg, norm_pow]
      have hq3le : ‖q‖ * ‖q‖ ^ 2 ≤ 1 := by
        have hqle := hsource.1.le
        have hq2le := pow_le_one₀ (norm_nonneg q) hqle (n := 2)
        nlinarith [norm_nonneg q]
      calc
        ‖b‖ * ‖q‖ * ‖q‖ ^ 2 ≤ ‖b‖ * 1 := by
          nlinarith [norm_nonneg b]
        _ < 1 := by simpa using hsource.2
    · exact norm_sq_lt_one q hsource.1
  have h1 := one_add_ne_zero_of_norm_lt_one b hsource.2
  have hbq : ‖b * q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hsource.2 hsource.1.le
  have h1q := one_add_ne_zero_of_norm_lt_one (b * q) hbq
  have hpow :
      (b ^ 2 * q ^ 3) ^ n *
          (q ^ 2) ^ (n * (n - 1)) =
        b ^ (2 * n) * q ^ (2 * n ^ 2 + n) := by
    have hbpow : (b ^ 2) ^ n = b ^ (2 * n) := by
      rw [← pow_mul]
    have hq3pow : (q ^ 3) ^ n = q ^ (3 * n) := by
      rw [← pow_mul]
    have hq2pow : (q ^ 2) ^ (n * (n - 1)) =
        q ^ (2 * (n * (n - 1))) := by
      rw [← pow_mul]
    rw [mul_pow, hbpow, hq3pow, hq2pow]
    calc
      b ^ (2 * n) * q ^ (3 * n) * q ^ (2 * (n * (n - 1))) =
          b ^ (2 * n) * q ^ (3 * n + 2 * (n * (n - 1))) := by
        rw [pow_add]
        ring
      _ = b ^ (2 * n) * q ^ (2 * n ^ 2 + n) := by
        congr 2
        cases n with
        | zero => simp
        | succ n =>
            rw [Nat.succ_sub_one]
            ring
  have hlinear :
      a * q ^ 2 * (q ^ 2) ^ (2 * n) = a * q ^ (4 * n + 2) := by
    rw [show (q ^ 2) ^ (2 * n) = q ^ (4 * n) by
      rw [← pow_mul]
      congr 1
      ring]
    calc
      a * q ^ 2 * q ^ (4 * n) = a * q ^ (2 + 4 * n) := by
        rw [pow_add]
        ring
      _ = a * q ^ (4 * n + 2) := by
        congr 2
        ring
  rw [show -b * q * q ^ 2 = -b * q ^ 3 by ring]
  have hTQ' :
      RNotes.Upstream.finiteQPoch (-b * q ^ 3) (q ^ 2) n ≠ 0 := by
    convert hTQ using 1 <;> (try rfl) <;> simp [rfT] <;> ring
  have h1q' : 1 + q * b ≠ 0 := by
    convert h1q using 1 <;> (try rfl) <;> ring
  calc
    _ = RNotes.Upstream.finiteQPoch (-a * q / b) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-a * q ^ 2 / b) (q ^ 2) n *
            (b ^ (2 * n) * q ^ (2 * n ^ 2 + n)) *
            (1 - a * q ^ (4 * n + 2)) /
          (RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-b * q ^ 3) (q ^ 2) n) := by
      rw [← hpow, hlinear]
      ring
    _ = _ := by
      field_simp [hB, hTQ', h1, h1q, h1q']

theorem rfLeftTerm_eq_intermediate (a b q : ℂ)
    (hsource : sourceDomain b q) (n : ℕ) :
    RogersFine.leftTerm
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) n =
      (1 + b) * literalIntermediateTerm a b q n := by
  have hB := rogersFineDenominatorAdmissible b q hsource n
  have h1 := one_add_ne_zero_of_norm_lt_one b hsource.2
  unfold RogersFine.leftTerm literalIntermediateTerm rfA rfB rfT
  rw [finiteQPoch_negB_succ_shift b q n]
  field_simp [hB, h1]

theorem rfLeftSeries_eq_intermediate (a b q : ℂ)
    (hsource : sourceDomain b q) :
    RogersFine.leftSeries
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) =
      (1 + b) * literalIntermediateSeries a b q := by
  rw [RogersFine.leftSeries, literalIntermediateSeries,
    ← tsum_mul_left]
  exact tsum_congr (rfLeftTerm_eq_intermediate a b q hsource)

theorem literalRightTerm_summable (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    Summable (literalRightTerm a b q) := by
  exact (continuedRightTerm_summable a b q hsource).congr
    fun n => (literalRightTerm_eq_continued a b q hb0 n).symm

theorem rfRightSeries_eq_right (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    RogersFine.literalRightSeries
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) =
      (1 + b) * (1 + b * q) * literalRightSeries a b q := by
  have hright := literalRightTerm_summable a b q hsource hb0
  have heven : Summable (fun n : ℕ => literalRightTerm a b q (2 * n)) :=
    hright.comp_injective (fun _ _ h => by omega)
  have hodd : Summable
      (fun n : ℕ => literalRightTerm a b q (2 * n + 1)) :=
    hright.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd
    (f := literalRightTerm a b q) heven hodd
  rw [RogersFine.literalRightSeries]
  calc
    (∑' n : ℕ, RogersFine.literalRightTerm
          (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) n) =
        ∑' n : ℕ, (1 + b) * (1 + b * q) *
          (literalRightTerm a b q (2 * n) +
            literalRightTerm a b q (2 * n + 1)) := by
      exact tsum_congr (rfRightTerm_eq_pair a b q hsource hb0)
    _ = (1 + b) * (1 + b * q) *
        (∑' n : ℕ, (literalRightTerm a b q (2 * n) +
          literalRightTerm a b q (2 * n + 1))) := by
      rw [tsum_mul_left]
    _ = (1 + b) * (1 + b * q) *
        ((∑' n : ℕ, literalRightTerm a b q (2 * n)) +
          ∑' n : ℕ, literalRightTerm a b q (2 * n + 1)) := by
      rw [heven.tsum_add hodd]
    _ = (1 + b) * (1 + b * q) *
        literalRightSeries a b q := by
      rw [literalRightSeries, hsplit]

/-- The Rogers--Fine stage of Entry 1.7.2 on the literal quotient locus. -/
theorem literalIntermediate_eq_right (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    literalIntermediateSeries a b q = literalRightSeries a b q := by
  by_cases hq0 : q = 0
  · subst q
    rw [literalIntermediateSeries, literalRightSeries]
    apply tsum_congr
    intro n
    cases n with
    | zero => simp [literalIntermediateTerm, literalRightTerm]
    | succ n =>
        simp [literalIntermediateTerm, literalRightTerm,
          RNotesQseries.triangular_succ]
  have hRF := RogersFine.regularLocusIdentity
    (rfA a b q) (rfB b q) (q ^ 2) (rfT b q)
      (rf_sourceDomain b q hsource)
      (rogersFineDenominatorAdmissible b q hsource)
      (by
        unfold rfB
        exact mul_ne_zero (neg_ne_zero.mpr hb0) (pow_ne_zero 2 hq0))
  rw [RogersFine.literalStatement,
    rfLeftSeries_eq_intermediate a b q hsource,
    rfRightSeries_eq_right a b q hsource hb0] at hRF
  have h1 := one_add_ne_zero_of_norm_lt_one b hsource.2
  have hbq : ‖b * q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hsource.2 hsource.1.le
  have h1q := one_add_ne_zero_of_norm_lt_one (b * q) hbq
  have hfactor : (1 + b) * (1 + b * q) ≠ 0 := mul_ne_zero h1 h1q
  apply mul_left_cancel₀ hfactor
  calc
    (1 + b) * (1 + b * q) * literalIntermediateSeries a b q =
        (1 + b * q) * ((1 + b) * literalIntermediateSeries a b q) := by
      ring
    _ = (1 + b) * (1 + b * q) * literalRightSeries a b q := by
      simpa [rfT] using hRF

theorem correctedIdentity_of_ne_zero (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    correctedStatement a b q := by
  have h := literalIntermediate_eq_right a b q hsource hb0
  rw [correctedStatement, continuedIntermediateSeries, continuedRightSeries]
  calc
    (∑' n : ℕ, continuedIntermediateTerm a b q n) =
        literalIntermediateSeries a b q := by
      rw [literalIntermediateSeries]
      exact tsum_congr fun n =>
        (literalIntermediateTerm_eq_continued a b q hb0 n).symm
    _ = literalRightSeries a b q := h
    _ = ∑' n : ℕ, continuedRightTerm a b q n := by
      rw [literalRightSeries]
      exact tsum_congr (literalRightTerm_eq_continued a b q hb0)

theorem correctedIdentity_zero (a q : ℂ) : correctedStatement a 0 q := by
  rw [correctedStatement, continuedIntermediateSeries, continuedRightSeries]
  exact tsum_congr (continuedIntermediateTerm_zero_eq_right a q)

/-- The denominator-safe Rogers--Fine form of Entry 1.7.2, including the
quotient-singular point `b=0`. -/
theorem correctedIdentity (a b q : ℂ) (hsource : sourceDomain b q) :
    correctedStatement a b q := by
  by_cases hb0 : b = 0
  · subst b
    exact correctedIdentity_zero a q
  · exact correctedIdentity_of_ne_zero a b q hsource hb0

/-- On the literal quotient locus, both continued series recover the exact
Rogers--Fine-stage series printed in the source proof. -/
theorem relationToSource (a b q : ℂ) (hb0 : b ≠ 0) :
    literalIntermediateSeries a b q = continuedIntermediateSeries a b q ∧
      literalRightSeries a b q = continuedRightSeries a b q := by
  constructor
  · rw [literalIntermediateSeries, continuedIntermediateSeries]
    exact tsum_congr (literalIntermediateTerm_eq_continued a b q hb0)
  · rw [literalRightSeries, continuedRightSeries]
    exact tsum_congr (literalRightTerm_eq_continued a b q hb0)

/-! ## The two Heine transformations on a safe local disk -/

def heineLocalDomain (a b q : ℂ) : Prop :=
  sourceDomain b q ∧ ‖a * q‖ < 1

theorem finiteEuler_mul_neg (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      calc
        RNotes.Upstream.finiteQPoch q q n * (1 - q * q ^ n) *
              (RNotes.Upstream.finiteQPoch (-q) q n *
                (1 - -q * q ^ n)) =
            (RNotes.Upstream.finiteQPoch q q n *
              RNotes.Upstream.finiteQPoch (-q) q n) *
                ((1 - q * q ^ n) * (1 + q * q ^ n)) := by ring
        _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              ((1 - q * q ^ n) * (1 + q * q ^ n)) := by rw [ih]
        _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              (1 - q ^ 2 * (q ^ 2) ^ n) := by
          rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
          rw [show q ^ (2 * n) = (q ^ n) ^ 2 by
            rw [← pow_mul, Nat.mul_comm]]
          ring

theorem local_parameter_denominator (a q : ℂ)
    (hlocal : ‖a * q‖ < 1) (hq : chapterDomain q) :
    ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) q n ≠ 0 :=
  Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (a * q) q hlocal hq

theorem local_parameter_even_denominator (a q : ℂ)
    (hlocal : ‖a * q‖ < 1) (hq : chapterDomain q) :
    ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0 := by
  apply Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · rw [show a * q ^ 2 = (a * q) * q by ring, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg (a * q)) hlocal hq.le
  · exact norm_sq_lt_one q hq

theorem standardLeftTerm_eq_rfLeftTerm (a b q : ℂ)
    (hsource : sourceDomain b q) (n : ℕ) :
    StandardHeine.leftTerm
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) n =
      RogersFine.leftTerm
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) n := by
  have hEuler := finiteEulerPochhammer_ne_zero
    (q ^ 2) (norm_sq_lt_one q hsource.1) n
  unfold StandardHeine.leftTerm RogersFine.leftTerm
  field_simp [hEuler]

theorem standardRightTerm_eq_heineLeftTerm (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0)
    (hq0 : q ≠ 0) (n : ℕ) :
    StandardHeine.rightTerm
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) n =
      Heine.leftTerm (a * q) (-b) (a * q) q (q ^ 2) n := by
  have hQ := finiteEulerPochhammer_ne_zero
    (q ^ 2) (norm_sq_lt_one q hlocal.1.1) n
  have haq := local_parameter_denominator a q hlocal.2 hlocal.1.1 (2 * n)
  have haq2 := local_parameter_even_denominator
    a q hlocal.2 hlocal.1.1 n
  have haqOdd :
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0 :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (a * q) (q ^ 2) hlocal.2 (norm_sq_lt_one q hlocal.1.1) n
  have haqOdd' :
      RNotes.Upstream.finiteQPoch (q * a) (q ^ 2) n ≠ 0 := by
    simpa [mul_comm] using haqOdd
  unfold StandardHeine.rightTerm Heine.leftTerm rfA rfB rfT
  rw [finiteQPoch_even_odd (-b) q n,
    finiteQPoch_even_odd (a * q) q n]
  have hratio : (-b * q ^ 2) / q ^ 2 = -b := by
    field_simp [hq0]
  have hAT : (-a * q / b) * (-b * q) = a * q ^ 2 := by
    field_simp [hb0]
  rw [hratio]
  rw [hAT, show a * q * q = a * q ^ 2 by ring]
  field_simp [hQ, haq, haq2, haqOdd, haqOdd']

theorem heineRightTerm_eq_literalLeftTerm (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) (n : ℕ) :
    Heine.rightTerm (a * q) (-b) (a * q) q (q ^ 2) n =
      (1 - a * q) * literalLeftTerm a b q n := by
  have hEuler := finiteEulerPochhammer_ne_zero q hlocal.1.1 n
  have haq3 :
      RNotes.Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n ≠ 0 := by
    apply Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    · rw [show a * q ^ 3 = (a * q) * q ^ 2 by ring, norm_mul,
        norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left
        (norm_nonneg (a * q)) hlocal.2
          (pow_le_one₀ (norm_nonneg q) hlocal.1.1.le)
    · exact norm_sq_lt_one q hlocal.1.1
  have hleftDen := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (a * q) (q ^ 2) hlocal.2 (norm_sq_lt_one q hlocal.1.1) (n + 1)
  have hfactor : 1 - a * q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hnorm : ‖a * q‖ = 1 := by simpa [← h]
    exact (ne_of_lt hlocal.2) hnorm
  have hshift := finiteQPoch_negB_succ_shift (-a * q) q n
  have hshift' :
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) =
        (1 - a * q) *
          RNotes.Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n := by
    convert hshift using 1 <;> (try rfl) <;> ring
  unfold Heine.rightTerm literalLeftTerm
  rw [show (a * q) / -b = -a * q / b by field_simp [hb0]]
  rw [show (a * q) * q ^ 2 = a * q ^ 3 by ring]
  rw [← finiteEuler_mul_neg q n, hshift']
  field_simp [hEuler, haq3, hleftDen, hfactor]
  ring

theorem standardLeftSeries_eq_rfLeftSeries (a b q : ℂ)
    (hsource : sourceDomain b q) :
    StandardHeine.leftSeries
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) =
      RogersFine.leftSeries
        (rfA a b q) (rfB b q) (q ^ 2) (rfT b q) := by
  rw [StandardHeine.leftSeries, RogersFine.leftSeries]
  exact tsum_congr (standardLeftTerm_eq_rfLeftTerm a b q hsource)

theorem standardRightSeries_eq_heineLeftSeries (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) (hq0 : q ≠ 0) :
    StandardHeine.rightSeries
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) =
      Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := by
  rw [StandardHeine.rightSeries, Heine.leftSeries]
  exact tsum_congr
    (standardRightTerm_eq_heineLeftTerm a b q hlocal hb0 hq0)

theorem heineRightSeries_eq_literalLeftSeries (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) :
    Heine.rightSeries (a * q) (-b) (a * q) q (q ^ 2) =
      (1 - a * q) * literalLeftSeries a b q := by
  rw [Heine.rightSeries, literalLeftSeries, ← tsum_mul_left]
  exact tsum_congr (heineRightTerm_eq_literalLeftTerm a b q hlocal hb0)

/-- On the local disk where both Heine transformations are represented by
their convergent series, the source's original left series is exactly the
Rogers--Fine intermediate series.  The proof keeps all infinite products
cross-multiplied until their nonvanishing has been established. -/
theorem literalLeft_eq_intermediate_local_of_q_ne_zero (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) (hq0 : q ≠ 0) :
    literalLeftSeries a b q = literalIntermediateSeries a b q := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hlocal.1.1
  have hT : ‖rfT b q‖ < 1 := by
    unfold rfT
    rw [norm_mul, norm_neg]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hlocal.1.2 hlocal.1.1.le
  have hAT : rfA a b q * rfT b q = a * q ^ 2 :=
    rf_linear_parameter a b q hb0
  have hcStandard :
      StandardHeine.DenominatorAdmissible (rfB b q) (q ^ 2) := by
    simpa [rfB, StandardHeine.DenominatorAdmissible,
      RogersFine.DenominatorAdmissible] using
        rogersFineDenominatorAdmissible b q hlocal.1
  have hatStandard :
      StandardHeine.DenominatorAdmissible
        (rfA a b q * rfT b q) (q ^ 2) := by
    rw [hAT]
    exact local_parameter_even_denominator
      a q hlocal.2 hlocal.1.1
  have hstandard := StandardHeine.transformation_crossMultiplied
    (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q)
      hQ hQ (pow_ne_zero 2 hq0) hT hcStandard hatStandard
  rw [standardLeftSeries_eq_rfLeftSeries a b q hlocal.1,
    standardRightSeries_eq_heineLeftSeries a b q hlocal hb0 hq0,
    rfLeftSeries_eq_intermediate a b q hlocal.1, hAT] at hstandard
  have hBshift := qPochhammerInfinity_one_step (-b) (q ^ 2) hQ
  have hBshift' :
      qPochhammerInfinity (-b) (q ^ 2) =
        (1 + b) * qPochhammerInfinity (-b * q ^ 2) (q ^ 2) := by
    convert hBshift using 1 <;> (try rfl) <;> ring
  have hstandard' :
      qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          literalIntermediateSeries a b q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := by
    rw [hBshift']
    calc
      (1 + b) * qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-b * q) (q ^ 2) *
            literalIntermediateSeries a b q =
          qPochhammerInfinity (-b * q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-b * q) (q ^ 2) *
            ((1 + b) * literalIntermediateSeries a b q) := by ring
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
            Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := by
        simpa [rfB, rfT] using hstandard

  have hcHeine : Heine.DenominatorAdmissible (a * q) q :=
    local_parameter_denominator a q hlocal.2 hlocal.1.1
  have hatNorm : ‖(a * q) * q ^ 2‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg (a * q)) hlocal.2 hQ.le
  have hatHeine :
      Heine.DenominatorAdmissible ((a * q) * q ^ 2) (q ^ 2) :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      ((a * q) * q ^ 2) (q ^ 2) hatNorm hQ
  have hheine := Heine.transformation_crossMultiplied
    (a * q) (-b) (a * q) q (q ^ 2)
      hlocal.1.1 (by simpa using hlocal.1.2) (neg_ne_zero.mpr hb0)
      hQ hcHeine hatHeine
  rw [heineRightSeries_eq_literalLeftSeries a b q hlocal hb0] at hheine
  have hAeven := qPochhammerInfinity_even_odd (a * q) q hlocal.1.1
  have hAeven' :
      qPochhammerInfinity (a * q) q =
        qPochhammerInfinity (a * q) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) := by
    convert hAeven using 1 <;> (try rfl) <;> ring
  have hBeven := qPochhammerInfinity_even_odd (-b) q hlocal.1.1
  have hBeven' :
      qPochhammerInfinity (-b) q =
        qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) := by
    convert hBeven using 1 <;> (try rfl) <;> ring
  have hAshift := qPochhammerInfinity_one_step (a * q) (q ^ 2) hQ
  have hAshift' :
      qPochhammerInfinity (a * q) (q ^ 2) =
        (1 - a * q) *
          qPochhammerInfinity (a * q ^ 3) (q ^ 2) := by
    convert hAshift using 1 <;> (try rfl) <;> ring
  rw [hAeven', hBeven',
    show (a * q) * q ^ 2 = a * q ^ 3 by ring] at hheine
  have hAproduct : qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q) (q ^ 2) hlocal.2 hQ
  have hheine' :
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) =
        qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          literalLeftSeries a b q := by
    apply mul_left_cancel₀ hAproduct
    calc
      qPochhammerInfinity (a * q) (q ^ 2) *
            (qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
              qPochhammerInfinity (q ^ 2) (q ^ 2) *
              Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2)) =
          (qPochhammerInfinity (a * q) (q ^ 2) *
              qPochhammerInfinity (a * q ^ 2) (q ^ 2)) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) *
              Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := by ring
      _ = (qPochhammerInfinity (-b) (q ^ 2) *
              qPochhammerInfinity (-b * q) (q ^ 2)) *
            qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
              ((1 - a * q) * literalLeftSeries a b q) := hheine
      _ = qPochhammerInfinity (a * q) (q ^ 2) *
            (qPochhammerInfinity (-b) (q ^ 2) *
              qPochhammerInfinity (-b * q) (q ^ 2) *
              literalLeftSeries a b q) := by rw [hAshift']; ring

  have hBproduct : qPochhammerInfinity (-b) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b) (q ^ 2) (by simpa using hlocal.1.2) hQ
  have hBqNorm : ‖-b * q‖ < 1 := by
    rw [norm_mul, norm_neg]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hlocal.1.2 hlocal.1.1.le
  have hBqProduct : qPochhammerInfinity (-b * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b * q) (q ^ 2) hBqNorm hQ
  apply mul_left_cancel₀ (mul_ne_zero hBproduct hBqProduct)
  calc
    qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          literalLeftSeries a b q =
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
          Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := hheine'.symm
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          Heine.leftSeries (a * q) (-b) (a * q) q (q ^ 2) := by ring
    _ = qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          literalIntermediateSeries a b q := hstandard'.symm

theorem literalLeftTerm_at_q_zero (a b : ℂ) (n : ℕ) :
    literalLeftTerm a b 0 n = (-b) ^ n := by
  have hzero : RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [RNotesQseries.qPochhammer, ih]
  simp [literalLeftTerm, RNotes.Upstream.finiteQPoch, hzero]
  ring

theorem literalIntermediateTerm_at_q_zero_succ (a b : ℂ) (n : ℕ) :
    literalIntermediateTerm a b 0 (n + 1) = 0 := by
  simp [literalIntermediateTerm]

theorem literalLeft_eq_intermediate_at_q_zero (a b : ℂ)
    (hb : ‖b‖ < 1) :
    literalLeftSeries a b 0 = literalIntermediateSeries a b 0 := by
  have hgeom := tsum_geometric_of_norm_lt_one (by simpa using hb : ‖-b‖ < 1)
  have hleft : literalLeftSeries a b 0 = (1 + b)⁻¹ := by
    rw [literalLeftSeries]
    simp_rw [literalLeftTerm_at_q_zero]
    simpa using hgeom
  have hright : literalIntermediateSeries a b 0 = (1 + b)⁻¹ := by
    rw [literalIntermediateSeries, tsum_eq_single 0]
    · simp [literalIntermediateTerm, RNotes.Upstream.finiteQPoch]
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact literalIntermediateTerm_at_q_zero_succ a b k
  exact hleft.trans hright.symm

/-- The complete two-Heine bridge on its natural local disk, including the
degenerate base `q=0`. -/
theorem literalLeft_eq_intermediate_local (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) :
    literalLeftSeries a b q = literalIntermediateSeries a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact literalLeft_eq_intermediate_at_q_zero a b hlocal.1.2
  · exact literalLeft_eq_intermediate_local_of_q_ne_zero
      a b q hlocal hb0 hq0

/-- Source-facing Entry 1.7.2 on the disk used to establish the two Heine
transformations.  Removing the auxiliary `‖a*q‖<1` restriction is the
subsequent analytic-continuation step. -/
theorem literalIdentity_local (a b q : ℂ)
    (hlocal : heineLocalDomain a b q) (hb0 : b ≠ 0) :
    literalStatement a b q := by
  rw [literalStatement]
  exact (literalLeft_eq_intermediate_local a b q hlocal hb0).trans
    (literalIntermediate_eq_right a b q hlocal.1 hb0)

/-! ## Globally denominator-free two-Heine bridge

Multiplying the printed left side by `(a*q;q^2)_infinity` replaces its
finite denominator by an infinite tail.  This is polynomial/entire in the
parameter and remains meaningful at every temporary Heine pole. -/

noncomputable def clearedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-q) q n *
      Entry_1_3_2.scaledFinitePoch b (a * q) q n *
      qPochhammerInfinity
        ((a * q) * (q ^ 2) ^ (n + 1)) (q ^ 2)

noncomputable def clearedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a b q n

noncomputable def fullyCorrectedStatement (a b q : ℂ) : Prop :=
  clearedLeftSeries a b q =
    qPochhammerInfinity (a * q) (q ^ 2) *
      continuedRightSeries a b q

theorem heineExtendedRightTerm_eq_clearedLeftTerm (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) (n : ℕ) :
    Heine.extendedRightTerm (a * q) (-b) (a * q) q (q ^ 2) n =
      clearedLeftTerm a b q n := by
  have hEuler := finiteEulerPochhammer_ne_zero q hsource.1 n
  have hscaled := Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
    b (a * q) q hb0 n
  unfold Heine.extendedRightTerm clearedLeftTerm
  rw [show (a * q) / -b = -a * q / b by field_simp [hb0]]
  rw [show (a * q) * q ^ 2 * (q ^ 2) ^ n =
      (a * q) * (q ^ 2) ^ (n + 1) by rw [pow_succ]; ring]
  rw [← finiteEuler_mul_neg q n]
  rw [show (-b) ^ n = (-1 : ℂ) ^ n * b ^ n by
    simpa using (mul_pow (-1 : ℂ) b n)]
  rw [← hscaled]
  field_simp [hEuler]

theorem heineExtendedRightSeries_eq_clearedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    Heine.extendedRightSeries (a * q) (-b) (a * q) q (q ^ 2) =
      clearedLeftSeries a b q := by
  rw [Heine.extendedRightSeries, clearedLeftSeries]
  exact tsum_congr
    (heineExtendedRightTerm_eq_clearedLeftTerm a b q hsource hb0)

theorem standardExtendedLeftTerm_eq_product_intermediateTerm
    (a b q : ℂ) (hsource : sourceDomain b q) (n : ℕ) :
    StandardHeine.extendedLeftTerm
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) n =
      qPochhammerInfinity (-b) (q ^ 2) *
        literalIntermediateTerm a b q n := by
  have hQ := norm_sq_lt_one q hsource.1
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hden :
      RNotes.Upstream.finiteQPoch (-b) (q ^ 2) (n + 1) ≠ 0 :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-b) (q ^ 2) (by simpa using hsource.2) hQ (n + 1)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-b) (q ^ 2) hQ (n + 1)
  unfold StandardHeine.extendedLeftTerm literalIntermediateTerm
    rfA rfB rfT
  rw [hsplit]
  rw [show -b * (q ^ 2) ^ (n + 1) =
      (-b * q ^ 2) * (q ^ 2) ^ n by rw [pow_succ]; ring]
  field_simp [hEuler, hden]

theorem standardExtendedLeftSeries_eq_product_intermediateSeries
    (a b q : ℂ) (hsource : sourceDomain b q) :
    StandardHeine.extendedLeftSeries
        (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) =
      qPochhammerInfinity (-b) (q ^ 2) *
        literalIntermediateSeries a b q := by
  rw [StandardHeine.extendedLeftSeries, literalIntermediateSeries,
    ← tsum_mul_left]
  exact tsum_congr
    (standardExtendedLeftTerm_eq_product_intermediateTerm
      a b q hsource)

theorem heineExtendedLeftTerm_eq_product_standardRightTerm
    (a b q : ℂ) (hsource : sourceDomain b q)
    (hb0 : b ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    Heine.extendedLeftTerm (a * q) (-b) (a * q) q (q ^ 2) n =
      qPochhammerInfinity (a * q) (q ^ 2) *
        StandardHeine.extendedRightTerm
          (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) n := by
  have hQ := norm_sq_lt_one q hsource.1
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  have hratio : (rfB b q) / q ^ 2 = -b := by
    unfold rfB
    field_simp [hq0]
  have hAT : rfA a b q * rfT b q = a * q ^ 2 :=
    rf_linear_parameter a b q hb0
  have hfinite := finiteQPoch_even_odd (-b) q n
  have hinfinite := qPochhammerInfinity_even_odd
    ((a * q) * (q ^ 2) ^ n) q hsource.1
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) (q ^ 2) hQ n
  unfold Heine.extendedLeftTerm StandardHeine.extendedRightTerm
  rw [hratio, hAT, hfinite, hinfinite, hsplit]
  rw [show rfT b q = -b * q by rfl]
  rw [show (a * q) * (q ^ 2) ^ n * q =
      (a * q ^ 2) * (q ^ 2) ^ n by ring]
  field_simp [hEuler]

theorem heineExtendedLeftSeries_eq_product_standardRightSeries
    (a b q : ℂ) (hsource : sourceDomain b q)
    (hb0 : b ≠ 0) (hq0 : q ≠ 0) :
    Heine.extendedLeftSeries (a * q) (-b) (a * q) q (q ^ 2) =
      qPochhammerInfinity (a * q) (q ^ 2) *
        StandardHeine.extendedRightSeries
          (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q) := by
  rw [Heine.extendedLeftSeries, StandardHeine.extendedRightSeries,
    ← tsum_mul_left]
  exact tsum_congr
    (heineExtendedLeftTerm_eq_product_standardRightTerm
      a b q hsource hb0 hq0)

/-- The denominator-free two-Heine bridge for arbitrary `a`.  No analytic
continuation is needed: temporary finite denominators have been replaced by
their infinite product tails before the two transformations are composed. -/
theorem clearedLeft_eq_product_intermediate_of_q_ne_zero
    (a b q : ℂ) (hsource : sourceDomain b q)
    (hb0 : b ≠ 0) (hq0 : q ≠ 0) :
    clearedLeftSeries a b q =
      qPochhammerInfinity (a * q) (q ^ 2) *
        literalIntermediateSeries a b q := by
  have hQ := norm_sq_lt_one q hsource.1
  have hT : ‖rfT b q‖ < 1 := by
    unfold rfT
    rw [norm_mul, norm_neg]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hsource.2 hsource.1.le
  have hstandard := StandardHeine.transformation_extended
    (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q)
      hQ hQ (pow_ne_zero 2 hq0) hT
  rw [standardExtendedLeftSeries_eq_product_intermediateSeries
    a b q hsource] at hstandard
  have hheine := Heine.transformation_extended
    (a * q) (-b) (a * q) q (q ^ 2)
      hsource.1 (by simpa using hsource.2) (neg_ne_zero.mpr hb0) hQ
  rw [heineExtendedLeftSeries_eq_product_standardRightSeries
      a b q hsource hb0 hq0,
    heineExtendedRightSeries_eq_clearedLeftSeries
      a b q hsource hb0] at hheine
  have hBeven := qPochhammerInfinity_even_odd (-b) q hsource.1
  have hBeven' :
      qPochhammerInfinity (-b) q =
        qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) := by
    convert hBeven using 1 <;> (try rfl) <;> ring
  rw [hBeven'] at hheine
  have hB : qPochhammerInfinity (-b) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b) (q ^ 2) (by simpa using hsource.2) hQ
  have hBqNorm : ‖-b * q‖ < 1 := by
    rw [norm_mul, norm_neg]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg b) hsource.2 hsource.1.le
  have hBq : qPochhammerInfinity (-b * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b * q) (q ^ 2) hBqNorm hQ
  apply mul_left_cancel₀ (mul_ne_zero hB hBq)
  calc
    qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          clearedLeftSeries a b q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (a * q) (q ^ 2) *
            StandardHeine.extendedRightSeries
              (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q)) := by
      simpa [mul_assoc] using hheine.symm
    _ = qPochhammerInfinity (a * q) (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            StandardHeine.extendedRightSeries
              (rfA a b q) (q ^ 2) (rfB b q) (q ^ 2) (rfT b q)) := by ring
    _ = qPochhammerInfinity (a * q) (q ^ 2) *
          (qPochhammerInfinity (rfT b q) (q ^ 2) *
            (qPochhammerInfinity (-b) (q ^ 2) *
              literalIntermediateSeries a b q)) := by rw [hstandard]
    _ = qPochhammerInfinity (-b) (q ^ 2) *
          qPochhammerInfinity (-b * q) (q ^ 2) *
          (qPochhammerInfinity (a * q) (q ^ 2) *
            literalIntermediateSeries a b q) := by
      simp only [rfT]
      ring

theorem clearedLeftTerm_at_q_zero (a b : ℂ) (n : ℕ) :
    clearedLeftTerm a b 0 n = (-b) ^ n := by
  have hzero : RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [RNotesQseries.qPochhammer, ih]
  rw [clearedLeftTerm]
  simp only [mul_zero]
  rw [Entry_1_4_6.scaledFinitePoch_zero_second b 0 n]
  simp [RNotes.Upstream.finiteQPoch, hzero,
    qPochhammerInfinity, qPochhammerFactor]
  ring

theorem continuedRightTerm_at_q_zero_succ (a b : ℂ) (n : ℕ) :
    continuedRightTerm a b 0 (n + 1) = 0 := by
  simp [continuedRightTerm, RNotesQseries.triangular_succ]

theorem clearedLeft_eq_product_right_at_q_zero (a b : ℂ)
    (hb : ‖b‖ < 1) : fullyCorrectedStatement a b 0 := by
  have hgeom := tsum_geometric_of_norm_lt_one (by simpa using hb : ‖-b‖ < 1)
  have hleft : clearedLeftSeries a b 0 = (1 + b)⁻¹ := by
    rw [clearedLeftSeries]
    simp_rw [clearedLeftTerm_at_q_zero]
    simpa using hgeom
  have hright : continuedRightSeries a b 0 = (1 + b)⁻¹ := by
    rw [continuedRightSeries, tsum_eq_single 0]
    · simp [continuedRightTerm, RNotes.Upstream.finiteQPoch]
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact continuedRightTerm_at_q_zero_succ a b k
  rw [fullyCorrectedStatement, hleft, hright]
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- Denominator-free Entry 1.7.2 for arbitrary `a` on the meaningful
quotient scale `b != 0`. -/
theorem fullyCorrectedIdentity_of_ne_zero (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0) :
    fullyCorrectedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact clearedLeft_eq_product_right_at_q_zero a b hsource.2
  · rw [fullyCorrectedStatement]
    calc
      clearedLeftSeries a b q =
          qPochhammerInfinity (a * q) (q ^ 2) *
            literalIntermediateSeries a b q :=
        clearedLeft_eq_product_intermediate_of_q_ne_zero
          a b q hsource hb0 hq0
      _ = qPochhammerInfinity (a * q) (q ^ 2) *
            continuedIntermediateSeries a b q := by
        rw [(relationToSource a b q hb0).1]
      _ = qPochhammerInfinity (a * q) (q ^ 2) *
            continuedRightSeries a b q := by
        rw [correctedIdentity a b q hsource]

theorem product_mul_literalLeftTerm_eq_clearedLeftTerm
    (a b q : ℂ) (hq : chapterDomain q) (hb0 : b ≠ 0)
    (hden : LeftDenominatorAdmissible a q) (n : ℕ) :
    qPochhammerInfinity (a * q) (q ^ 2) *
        literalLeftTerm a b q n = clearedLeftTerm a b q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) (q ^ 2) (norm_sq_lt_one q hq) (n + 1)
  have hn := hden n
  have hscaled := Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
    b (a * q) q hb0 n
  have hscaled' :
      RNotes.Upstream.finiteQPoch (-a * q / b) q n * b ^ n =
        Entry_1_3_2.scaledFinitePoch b (a * q) q n := by
    convert hscaled using 1 <;> (try rfl) <;> ring
  unfold literalLeftTerm clearedLeftTerm
  rw [hsplit, ← hscaled']
  field_simp [hn]

theorem product_mul_literalLeftSeries_eq_clearedLeftSeries
    (a b q : ℂ) (hsource : sourceDomain b q) (hb0 : b ≠ 0)
    (hden : LeftDenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) (q ^ 2) * literalLeftSeries a b q =
      clearedLeftSeries a b q := by
  rw [literalLeftSeries, clearedLeftSeries, ← tsum_mul_left]
  exact tsum_congr
    (product_mul_literalLeftTerm_eq_clearedLeftTerm
      a b q hsource.1 hb0 hden)

/-- The product-tail continuation recovers both printed quotient series on
their common regular locus. -/
theorem fullRelationToSource (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0)
    (hden : LeftDenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) (q ^ 2) * literalLeftSeries a b q =
        clearedLeftSeries a b q ∧
      literalRightSeries a b q = continuedRightSeries a b q := by
  exact ⟨product_mul_literalLeftSeries_eq_clearedLeftSeries
    a b q hsource hb0 hden, (relationToSource a b q hb0).2⟩

/-- Wherever every quotient printed by the source is defined, Entry 1.7.2
holds for arbitrary `a`.  The proof uses only product-tail Heine transforms;
the apparent intermediate poles never enter the statement. -/
theorem regularLocusIdentity (a b q : ℂ)
    (hsource : sourceDomain b q) (hb0 : b ≠ 0)
    (hden : LeftDenominatorAdmissible a q) : literalStatement a b q := by
  have hcorrected := fullyCorrectedIdentity_of_ne_zero a b q hsource hb0
  rw [fullyCorrectedStatement] at hcorrected
  have hleft := product_mul_literalLeftSeries_eq_clearedLeftSeries
    a b q hsource hb0 hden
  have hright := (relationToSource a b q hb0).2
  have hdenAll : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n => exact hden n
  have hproduct : qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q) (q ^ 2) (norm_sq_lt_one q hsource.1) hdenAll
  rw [literalStatement]
  apply mul_left_cancel₀ hproduct
  calc
    qPochhammerInfinity (a * q) (q ^ 2) *
          literalLeftSeries a b q = clearedLeftSeries a b q := hleft
    _ = qPochhammerInfinity (a * q) (q ^ 2) *
          continuedRightSeries a b q := hcorrected
    _ = qPochhammerInfinity (a * q) (q ^ 2) *
          literalRightSeries a b q := by rw [hright]

end RNotes.PartII.Chapter01.Entry_1_7_2


