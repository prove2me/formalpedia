-- Prove2me | Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
-- name    : RNotes_PartII_Chapter01_Entry_1_7_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:19:17.372232+00:00
-- url     : https://prove2.me/theorems/807bc667-dc67-54d0-b085-5f4c357ce211
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_3
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 79 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_3 of the rnote repository at 163a232e.

import Definitions.hex_b4.hex_af.Def_RNotes_PartII_Chapter01_Entry_1_7_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.3

Entry 1.7.3, printed page 30 and notebook page 30, states, for arbitrary
complex `a` and `c`,

    sum (c/a;q)_n a^n q^(n(n+1)/2) / ((q;q)_n (a*q;q)_n)
      = (c*q;q^2)_infinity / (a*q;q)_infinity *
          sum (-1)^n (a^2*q/c;q^2)_n c^n q^(n^2+n) /
            ((q^2;q^2)_n (c*q;q^2)_n).

The printed parameter claim omits several regularity conditions.  In
particular, its two quotient parameters are undefined at `a=0` or `c=0`,
and either finite denominator family can vanish.  The primary formal
identity therefore homogenizes the two quotient numerators and absorbs the
finite denominators into the two outside infinite products.

The proof developed here is elementary and differs from the book's chain of
limiting Heine transformations.  Expanding the homogeneous finite products
and the remaining product tails produces two absolutely summable triple
series.  On the left, a signed finite convolution kills every odd power of
`a`; on the right, an even--odd finite convolution merges two base-`q^2`
Euler denominators into one base-`q` denominator.  Both sides thereby reduce
to the same explicit bivariate series.  The two convolution evaluations are
reused from Entries 1.5.2 and 1.5.1, respectively.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_3

open RNotes
open scoped Topology

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def LeftDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) q n ≠ 0

def RightDenominatorAdmissible (c q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) n ≠ 0

/-- Ordinary well-definedness of every quotient printed in the entry. -/
def LiteralAdmissible (a c q : ℂ) : Prop :=
  a ≠ 0 ∧ c ≠ 0 ∧
    LeftDenominatorAdmissible a q ∧ RightDenominatorAdmissible c q

noncomputable def literalLeftTerm (a c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / a) q n * a ^ n *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (a * q) q n)

noncomputable def literalLeftSeries (a c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a c q n

noncomputable def literalRightTerm (a c q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a ^ 2 * q / c) (q ^ 2) n *
      c ^ n * q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) n)

noncomputable def literalRightSeries (a c q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a c q n

noncomputable def literalStatement (a c q : ℂ) : Prop :=
  literalLeftSeries a c q =
    qPochhammerInfinity (c * q) (q ^ 2) /
      qPochhammerInfinity (a * q) q * literalRightSeries a c q

/-- The homogeneous form of `a^n*(c/a;q)_n`. -/
noncomputable def leftHomogeneousPoch (a c q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer a c q n

/-- The homogeneous form of `c^n*(a^2*q/c;q^2)_n`. -/
noncomputable def rightHomogeneousPoch (a c q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer c (a ^ 2 * q) (q ^ 2) n

/-- The left summand after multiplication by `(a*q;q)_infinity`. -/
noncomputable def continuedLeftTerm (a c q : ℂ) (n : ℕ) : ℂ :=
  leftHomogeneousPoch a c q n *
      q ^ RNotesQseries.triangular n /
      RNotes.Upstream.finiteQPoch q q n *
    qPochhammerInfinity ((a * q) * q ^ n) q

noncomputable def continuedLeftSeries (a c q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a c q n

/-- The right summand after multiplication by `(c*q;q^2)_infinity`. -/
noncomputable def continuedRightTerm (a c q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * rightHomogeneousPoch a c q n *
      q ^ (n ^ 2 + n) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
    qPochhammerInfinity ((c * q) * (q ^ 2) ^ n) (q ^ 2)

noncomputable def continuedRightSeries (a c q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a c q n

noncomputable def correctedStatement (a c q : ℂ) : Prop :=
  continuedLeftSeries a c q = continuedRightSeries a c q

/-- The printed universal parameter claim includes undefined quotient
parameters and zero finite denominators. -/
theorem printedDomain_not_literalAdmissible :
    ∃ a c q : ℂ, chapterDomain q ∧ ¬ LiteralAdmissible a c q := by
  refine ⟨0, 0, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · simp [LiteralAdmissible]

/-! ## Homogeneous and product-tail bridges -/

theorem leftHomogeneousPoch_eq_literal (a c q : ℂ) (n : ℕ)
    (ha : a ≠ 0) :
    leftHomogeneousPoch a c q n =
      RNotes.Upstream.finiteQPoch (c / a) q n * a ^ n := by
  rw [leftHomogeneousPoch,
    Entry_1_6_1.affinePochhammer_eq_scaled a c q n ha]
  ring

theorem rightHomogeneousPoch_eq_literal (a c q : ℂ) (n : ℕ)
    (hc : c ≠ 0) :
    rightHomogeneousPoch a c q n =
      RNotes.Upstream.finiteQPoch (a ^ 2 * q / c) (q ^ 2) n * c ^ n := by
  rw [rightHomogeneousPoch,
    Entry_1_6_1.affinePochhammer_eq_scaled
      c (a ^ 2 * q) (q ^ 2) n hc]
  ring

theorem product_mul_literalLeftTerm_eq_continuedLeftTerm
    (a c q : ℂ) (n : ℕ) (hq : chapterDomain q)
    (ha : a ≠ 0) (hden : LeftDenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) q * literalLeftTerm a c q n =
      continuedLeftTerm a c q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have haFinite := hden n
  rw [hsplit, literalLeftTerm, continuedLeftTerm,
    leftHomogeneousPoch_eq_literal a c q n ha]
  field_simp [hEuler, haFinite]

theorem product_mul_literalRightTerm_eq_continuedRightTerm
    (a c q : ℂ) (n : ℕ) (hq : chapterDomain q)
    (hc : c ≠ 0) (hden : RightDenominatorAdmissible c q) :
    qPochhammerInfinity (c * q) (q ^ 2) * literalRightTerm a c q n =
      continuedRightTerm a c q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (c * q) (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hcFinite := hden n
  rw [hsplit, literalRightTerm, continuedRightTerm,
    rightHomogeneousPoch_eq_literal a c q n hc]
  field_simp [hEuler, hcFinite]

/-! ## Euler's product series in backward-triangular form -/

noncomputable def eulerProductTerm (Q z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * z ^ n *
    Q ^ Entry_1_6_1.backwardTriangular n /
      RNotes.Upstream.finiteQPoch Q Q n

noncomputable def eulerProductSeries (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, eulerProductTerm Q z n

theorem eulerProductTerm_eq_parameterTerm (Q z : ℂ) (n : ℕ)
    (hQ0 : Q ≠ 0) :
    eulerProductTerm Q z n =
      Entry_1_4_6.eulerParameterTerm Q (-z / Q) n := by
  unfold eulerProductTerm Entry_1_4_6.eulerParameterTerm
  rw [Entry_1_6_1.backwardTriangular]
  have htri : n * (n - 1) / 2 + n =
      RNotesQseries.triangular n := by
    exact Entry_1_6_1.backwardTriangular_add n
  rw [div_pow]
  field_simp [pow_ne_zero n hQ0]
  have hpow :
      Q ^ (n * (n - 1) / 2) * Q ^ n =
        Q ^ RNotesQseries.triangular n := by
    rw [← pow_add, htri]
  apply congrArg (fun x : ℂ =>
    x / RNotes.Upstream.finiteQPoch Q Q n)
  rw [neg_pow]
  field_simp [pow_ne_zero n hQ0]
  linear_combination ((-1 : ℂ) ^ n * z ^ n) * hpow

theorem eulerProductTerm_zero_base_of_two_le (z : ℂ) (n : ℕ)
    (hn : 2 ≤ n) :
    eulerProductTerm 0 z n = 0 := by
  have hn1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le hn
  have hprod : 2 ≤ n * (n - 1) := by
    calc
      2 = 2 * 1 := by omega
      _ ≤ n * (n - 1) := Nat.mul_le_mul hn hn1
  have hback : 0 < Entry_1_6_1.backwardTriangular n := by
    rw [Entry_1_6_1.backwardTriangular]
    exact Nat.div_pos hprod (by norm_num)
  simp [eulerProductTerm, zero_pow hback.ne']

theorem eulerProductTerm_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (eulerProductTerm Q z) := by
  by_cases hQ0 : Q = 0
  · subst Q
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact eulerProductTerm_zero_base_of_two_le z n (by omega)
  · exact (Entry_1_4_8.eulerParameterSeries_summable Q (-z / Q) hQ).congr
      (fun n => (eulerProductTerm_eq_parameterTerm Q z n hQ0).symm)

@[simp] theorem qPochhammerInfinity_zero_base (z : ℂ) :
    qPochhammerInfinity z 0 = 1 - z := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    z 0 (by norm_num) 1
  simpa [RNotes.Upstream.finiteQPoch, qPochhammerInfinity,
    qPochhammerFactor] using hsplit

theorem eulerProductSeries_eq_product (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    eulerProductSeries Q z = qPochhammerInfinity z Q := by
  by_cases hQ0 : Q = 0
  · subst Q
    rw [eulerProductSeries, tsum_eq_sum (s := {0, 1})]
    · simp [eulerProductTerm, Entry_1_6_1.backwardTriangular,
        qPochhammerInfinity_zero_base]
      ring
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact eulerProductTerm_zero_base_of_two_le z n (by omega)
  · rw [eulerProductSeries]
    calc
      (∑' n : ℕ, eulerProductTerm Q z n) =
          Entry_1_4_6.eulerParameterSeries Q (-z / Q) := by
        rw [Entry_1_4_6.eulerParameterSeries]
        exact tsum_congr fun n =>
          eulerProductTerm_eq_parameterTerm Q z n hQ0
      _ = qPochhammerInfinity (-(-z / Q) * Q) Q := by
        rw [Entry_1_4_6.eulerParameterSeries_eq_product Q (-z / Q) hQ]
      _ = qPochhammerInfinity z Q := by
        congr 2
        field_simp [hQ0]

/-! ## The common bivariate coefficient series -/

/-- After all finite expansions, both sides have this coefficient of
`a^(2*j)*c^s`. -/
noncomputable def commonTerm (a c q : ℂ) (j s : ℕ) : ℂ :=
  (-1 : ℂ) ^ s * a ^ (2 * j) * c ^ s *
      q ^ (RNotesQseries.triangular (2 * j) +
        (2 * j) * s + s ^ 2) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
      RNotes.Upstream.finiteQPoch q q s)

noncomputable def commonSeries (a c q : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, commonTerm a c q p.1 p.2

/-- The left triple kernel.  The first two axes are, respectively, the
Euler-tail index and the residual degree of the homogeneous finite product;
the third axis is the degree of `c`. -/
noncomputable def leftKernel (a c q : ℂ) (s m u : ℕ) : ℂ :=
  (-1 : ℂ) ^ s * c ^ s * a ^ (m + u) * (-1 : ℂ) ^ m *
      q ^ (RNotesQseries.triangular (m + u) +
        (m + u) * s + s ^ 2) /
    (RNotes.Upstream.finiteQPoch q q s *
      RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch q q u)

/-- The right triple kernel.  Here `j` is half the degree of `a`; the other
two axes split the total degree of `c`. -/
noncomputable def rightKernel (a c q : ℂ) (j u m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (u + m) * a ^ (2 * j) * c ^ (u + m) *
      q ^ (2 * j ^ 2 + j + (u + m) ^ 2 +
        2 * j * (u + m) + u) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) u *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)

theorem leftKernel_totalDegree (a c q : ℂ) (s m u k : ℕ)
    (hdegree : m + u = k) :
    leftKernel a c q s m u =
      ((-1 : ℂ) ^ s * c ^ s * a ^ k *
          q ^ (RNotesQseries.triangular k + k * s + s ^ 2) /
        RNotes.Upstream.finiteQPoch q q s) *
      ((-1 : ℂ) ^ m /
        (RNotes.Upstream.finiteQPoch q q m *
          RNotes.Upstream.finiteQPoch q q u)) := by
  subst k
  unfold leftKernel
  ring

theorem leftAntidiagonal_eq_finiteConvolution
    (a c q : ℂ) (s k : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        leftKernel a c q s p.1 p.2) =
      ((-1 : ℂ) ^ s * c ^ s * a ^ k *
          q ^ (RNotesQseries.triangular k + k * s + s ^ 2) /
        RNotes.Upstream.finiteQPoch q q s) *
      Entry_1_5_2.finiteConvolution q k := by
  let C : ℂ :=
    (-1 : ℂ) ^ s * c ^ s * a ^ k *
        q ^ (RNotesQseries.triangular k + k * s + s ^ 2) /
      RNotes.Upstream.finiteQPoch q q s
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, leftKernel a c q s p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          C * ((-1 : ℂ) ^ p.1 /
            (RNotes.Upstream.finiteQPoch q q p.1 *
              RNotes.Upstream.finiteQPoch q q p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact leftKernel_totalDegree a c q s p.1 p.2 k
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = C * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (-1 : ℂ) ^ p.1 /
            (RNotes.Upstream.finiteQPoch q q p.1 *
              RNotes.Upstream.finiteQPoch q q p.2)) := by
      rw [Finset.mul_sum]
    _ = C * Entry_1_5_2.finiteConvolution q k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rfl
    _ = _ := rfl

theorem leftEvenAntidiagonal_eq_commonTerm
    (a c q : ℂ) (s j : ℕ) (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * j),
        leftKernel a c q s p.1 p.2) = commonTerm a c q j s := by
  rw [leftAntidiagonal_eq_finiteConvolution,
    Entry_1_5_2.finiteConvolution_even q j hq]
  unfold commonTerm
  ring

theorem leftOddAntidiagonal_eq_zero
    (a c q : ℂ) (s j : ℕ) (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * j + 1),
        leftKernel a c q s p.1 p.2) = 0 := by
  rw [leftAntidiagonal_eq_finiteConvolution,
    Entry_1_5_2.finiteConvolution_odd q j hq, mul_zero]

theorem rightKernel_totalDegree (a c q : ℂ) (j u m s : ℕ)
    (hdegree : u + m = s) :
    rightKernel a c q j u m =
      ((-1 : ℂ) ^ s * a ^ (2 * j) * c ^ s *
          q ^ (2 * j ^ 2 + j + s ^ 2 + 2 * j * s) /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j) *
      (q ^ u /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) u *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)) := by
  subst s
  unfold rightKernel
  ring

theorem rightAntidiagonal_eq_commonTerm
    (a c q : ℂ) (j s : ℕ) (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        rightKernel a c q j p.1 p.2) = commonTerm a c q j s := by
  let C : ℂ :=
    (-1 : ℂ) ^ s * a ^ (2 * j) * c ^ s *
        q ^ (2 * j ^ 2 + j + s ^ 2 + 2 * j * s) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, rightKernel a c q j p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          C * (q ^ p.1 /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact rightKernel_totalDegree a c q j p.1 p.2 s
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = C * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          q ^ p.1 /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      rw [Finset.mul_sum]
    _ = C * Entry_1_5_1.finiteConvolution q s := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rfl
    _ = C * (1 / RNotes.Upstream.finiteQPoch q q s) := by
      rw [Entry_1_5_1.finiteConvolution_eq q s hq]
    _ = commonTerm a c q j s := by
      unfold C commonTerm
      rw [Entry_1_7_2.triangular_even]
      ring

/-! ## Absolute convergence of the elementary kernels -/

/-- The left kernel is a product of three one-variable Euler-type terms and
one harmless cross power.  This factorization is also the analytic reason
that its coefficient rearrangements are legitimate. -/
theorem leftKernel_eq_axes (a c q : ℂ) (s m u : ℕ) :
    leftKernel a c q s m u =
      Entry_1_6_1.squareTerm (-c) q s *
        Entry_1_4_6.eulerParameterTerm q (-a) m *
        Entry_1_4_6.eulerParameterTerm q a u *
        q ^ (m * u + (m + u) * s) := by
  have hexp :
      RNotesQseries.triangular (m + u) + (m + u) * s + s ^ 2 =
        s ^ 2 + RNotesQseries.triangular m +
          RNotesQseries.triangular u +
          (m * u + (m + u) * s) := by
    rw [Entry_1_7_1.triangular_add]
    omega
  unfold leftKernel Entry_1_6_1.squareTerm
    Entry_1_4_6.eulerParameterTerm
  rw [hexp]
  simp only [pow_add]
  ring

/-- The first axis of the right kernel. -/
noncomputable def rightJAxis (a q : ℂ) (j : ℕ) : ℂ :=
  a ^ (2 * j) * q ^ (2 * j ^ 2 + j) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j

/-- The second axis of the right kernel. -/
noncomputable def rightUAxis (c q : ℂ) (u : ℕ) : ℂ :=
  (-1 : ℂ) ^ u * c ^ u * q ^ (u ^ 2 + u) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) u

/-- The third axis of the right kernel. -/
noncomputable def rightMAxis (c q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * c ^ m * q ^ (m ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m

theorem rightKernel_eq_axes (a c q : ℂ) (j u m : ℕ) :
    rightKernel a c q j u m =
      rightJAxis a q j * rightUAxis c q u * rightMAxis c q m *
        q ^ (2 * u * m + 2 * j * (u + m)) := by
  have hexp :
      2 * j ^ 2 + j + (u + m) ^ 2 + 2 * j * (u + m) + u =
        (2 * j ^ 2 + j) + (u ^ 2 + u) + m ^ 2 +
          (2 * u * m + 2 * j * (u + m)) := by ring
  unfold rightKernel rightJAxis rightUAxis rightMAxis
  rw [hexp]
  simp only [pow_add]
  ring

set_option maxHeartbeats 400000 in
theorem leftKernel_summable (a c q : ℂ) (hq : chapterDomain q) :
    Summable (fun p : ℕ × (ℕ × ℕ) =>
      leftKernel a c q p.1 p.2.1 p.2.2) := by
  have hs := Entry_1_6_1.squareTerm_summable (-c) q hq
  have hm := Entry_1_4_8.eulerParameterSeries_summable q (-a) hq
  have hu := Entry_1_4_8.eulerParameterSeries_summable q a hq
  have hmu : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_4_6.eulerParameterTerm q (-a) p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q a p.2‖) :=
    hm.norm.mul_of_nonneg hu.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hmajor : Summable (fun p : ℕ × (ℕ × ℕ) =>
      ‖Entry_1_6_1.squareTerm (-c) q p.1‖ *
        (‖Entry_1_4_6.eulerParameterTerm q (-a) p.2.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q a p.2.2‖)) :=
    hs.norm.mul_of_nonneg hmu
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply hmajor.of_norm_bounded
  rintro ⟨s, m, u⟩
  have hcross : ‖q‖ ^ (m * u + (m + u) * s) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [leftKernel_eq_axes a c q s m u,
    norm_mul, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one, mul_assoc] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (mul_nonneg
          (norm_nonneg (Entry_1_6_1.squareTerm (-c) q s))
          (norm_nonneg (Entry_1_4_6.eulerParameterTerm q (-a) m)))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q a u))))

theorem rightJAxis_eq_squareTerm (a q : ℂ) (j : ℕ) :
    rightJAxis a q j =
      Entry_1_5_1.squareTerm (a ^ 2) q j * q ^ (j ^ 2 + j) := by
  unfold rightJAxis Entry_1_5_1.squareTerm
  rw [pow_mul]
  have hexp : 2 * j ^ 2 + j = j ^ 2 + (j ^ 2 + j) := by ring
  rw [hexp, pow_add]
  ring

theorem rightUAxis_eq_eulerParameterTerm (c q : ℂ) (u : ℕ) :
    rightUAxis c q u =
      Entry_1_4_6.eulerParameterTerm (q ^ 2) (-c) u := by
  unfold rightUAxis Entry_1_4_6.eulerParameterTerm
  have hexp : u ^ 2 + u = 2 * RNotesQseries.triangular u := by
    rw [RNotesQseries.two_mul_triangular]
    ring
  rw [hexp, pow_mul]
  ring

theorem rightMAxis_eq_squareTerm (c q : ℂ) (m : ℕ) :
    rightMAxis c q m = Entry_1_5_1.squareTerm (-c) q m := by
  unfold rightMAxis Entry_1_5_1.squareTerm
  ring

theorem rightJAxis_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (rightJAxis a q) := by
  have hsquare := Entry_1_5_1.squareTerm_summable (a ^ 2) q hq
  apply hsquare.norm.of_norm_bounded
  intro j
  have hcross : ‖q‖ ^ (j ^ 2 + j) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [rightJAxis_eq_squareTerm, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (norm_nonneg (Entry_1_5_1.squareTerm (a ^ 2) q j)))

theorem rightUAxis_summable (c q : ℂ) (hq : chapterDomain q) :
    Summable (rightUAxis c q) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  exact (Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) (-c) hq2).congr
    (fun u => (rightUAxis_eq_eulerParameterTerm c q u).symm)

theorem rightMAxis_summable (c q : ℂ) (hq : chapterDomain q) :
    Summable (rightMAxis c q) :=
  (Entry_1_5_1.squareTerm_summable (-c) q hq).congr
    (fun m => (rightMAxis_eq_squareTerm c q m).symm)

set_option maxHeartbeats 400000 in
theorem rightKernel_summable (a c q : ℂ) (hq : chapterDomain q) :
    Summable (fun p : ℕ × (ℕ × ℕ) =>
      rightKernel a c q p.1 p.2.1 p.2.2) := by
  have hj := rightJAxis_summable a q hq
  have hu := rightUAxis_summable c q hq
  have hm := rightMAxis_summable c q hq
  have hum : Summable (fun p : ℕ × ℕ =>
      ‖rightUAxis c q p.1‖ * ‖rightMAxis c q p.2‖) :=
    hu.norm.mul_of_nonneg hm.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hmajor : Summable (fun p : ℕ × (ℕ × ℕ) =>
      ‖rightJAxis a q p.1‖ *
        (‖rightUAxis c q p.2.1‖ * ‖rightMAxis c q p.2.2‖)) :=
    hj.norm.mul_of_nonneg hum
      (fun _ => norm_nonneg _) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  apply hmajor.of_norm_bounded
  rintro ⟨j, u, m⟩
  have hcross : ‖q‖ ^ (2 * u * m + 2 * j * (u + m)) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [rightKernel_eq_axes a c q j u m,
    norm_mul, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one, mul_assoc] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (mul_nonneg (norm_nonneg (rightJAxis a q j))
          (norm_nonneg (rightUAxis c q u)))
        (norm_nonneg (rightMAxis c q m))))

theorem commonTerm_eq_axes (a c q : ℂ) (j s : ℕ) :
    commonTerm a c q j s =
      rightJAxis a q j * Entry_1_6_1.squareTerm (-c) q s *
        q ^ (2 * j * s) := by
  unfold commonTerm rightJAxis Entry_1_6_1.squareTerm
  rw [Entry_1_7_2.triangular_even]
  have hexp : 2 * j ^ 2 + j + 2 * j * s + s ^ 2 =
      (2 * j ^ 2 + j) + s ^ 2 + 2 * j * s := by ring
  rw [hexp]
  simp only [pow_add]
  ring

theorem commonTerm_summable (a c q : ℂ) (hq : chapterDomain q) :
    Summable (fun p : ℕ × ℕ => commonTerm a c q p.1 p.2) := by
  have hj := rightJAxis_summable a q hq
  have hs := Entry_1_6_1.squareTerm_summable (-c) q hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖rightJAxis a q p.1‖ *
        ‖Entry_1_6_1.squareTerm (-c) q p.2‖) :=
    hj.norm.mul_of_nonneg hs.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨j, s⟩
  have hcross : ‖q‖ ^ (2 * j * s) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [commonTerm_eq_axes, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (rightJAxis a q j))
        (norm_nonneg (Entry_1_6_1.squareTerm (-c) q s))))

/-! ## Antidiagonal regrouping -/

/-- A reusable absolutely convergent antidiagonal regrouping lemma. -/
theorem tsum_prod_eq_tsum_antidiagonal (f : ℕ × ℕ → ℂ)
    (hf : Summable f) :
    (∑' p : ℕ × ℕ, f p) =
      ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p := by
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      f (x.2 : ℕ × ℕ)) := e.summable_iff.mpr hf
  calc
    (∑' p : ℕ × ℕ, f p) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          f (x.2 : ℕ × ℕ) := by
      exact (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          f (p : ℕ × ℕ) := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k) f

/-- At fixed `c`-degree, parity of the remaining total degree reduces the
left kernel to a row of the common bivariate series. -/
theorem leftFiber_eq_commonRow (a c q : ℂ) (s : ℕ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, leftKernel a c q s p.1 p.2) =
      ∑' j : ℕ, commonTerm a c q j s := by
  have hpair : Summable (fun p : ℕ × ℕ =>
      leftKernel a c q s p.1 p.2) :=
    (leftKernel_summable a c q hq).prod_factor s
  let A : ℕ → ℂ := fun k =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, leftKernel a c q s p.1 p.2
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      leftKernel a c q s (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hpair
  have houter : Summable (fun k : ℕ =>
      ∑' p : Finset.HasAntidiagonal.antidiagonal k,
        leftKernel a c q s (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) :=
    hsigma.sigma' fun _ => (hasSum_fintype _).summable
  have hA : Summable A := by
    apply houter.congr
    intro k
    simp only [A]
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
      (fun p : ℕ × ℕ => leftKernel a c q s p.1 p.2)
  have heven : Summable (fun j : ℕ => A (2 * j)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun j : ℕ => A (2 * j + 1)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hparity := tsum_even_add_odd (f := A) heven hodd
  calc
    (∑' p : ℕ × ℕ, leftKernel a c q s p.1 p.2) =
        ∑' k : ℕ, A k := by
      rw [tsum_prod_eq_tsum_antidiagonal _ hpair]
    _ = (∑' j : ℕ, A (2 * j)) + ∑' j : ℕ, A (2 * j + 1) :=
      hparity.symm
    _ = (∑' j : ℕ, commonTerm a c q j s) + ∑' _j : ℕ, (0 : ℂ) := by
      rw [tsum_congr fun j => leftEvenAntidiagonal_eq_commonTerm a c q s j hq,
        tsum_congr fun j => leftOddAntidiagonal_eq_zero a c q s j hq]
    _ = ∑' j : ℕ, commonTerm a c q j s := by simp

/-- At fixed `a`-degree, the ordinary finite convolution reduces the right
kernel to a column of the common bivariate series. -/
theorem rightFiber_eq_commonColumn (a c q : ℂ) (j : ℕ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, rightKernel a c q j p.1 p.2) =
      ∑' s : ℕ, commonTerm a c q j s := by
  have hpair : Summable (fun p : ℕ × ℕ =>
      rightKernel a c q j p.1 p.2) :=
    (rightKernel_summable a c q hq).prod_factor j
  calc
    (∑' p : ℕ × ℕ, rightKernel a c q j p.1 p.2) =
        ∑' s : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          rightKernel a c q j p.1 p.2 :=
      tsum_prod_eq_tsum_antidiagonal _ hpair
    _ = ∑' s : ℕ, commonTerm a c q j s := by
      exact tsum_congr fun s => rightAntidiagonal_eq_commonTerm a c q j s hq

/-! ## Recovering the two product-tail series -/

/-- The same left kernel, grouped first by the finite-product degrees and
then by the Euler-tail degree. -/
theorem leftKernel_degreeGrouping_summable (a c q : ℂ)
    (hq : chapterDomain q) :
    Summable (fun p : (ℕ × ℕ) × ℕ =>
      leftKernel a c q p.1.1 p.2 p.1.2) := by
  let e : ((ℕ × ℕ) × ℕ) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1.1, (p.2, p.1.2))
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := by rintro ⟨⟨s, u⟩, m⟩; rfl
      right_inv := by rintro ⟨s, m, u⟩; rfl }
  have h := e.summable_iff.mpr (leftKernel_summable a c q hq)
  simpa [e, Function.comp_def] using h

/-- The analogous finite-degree grouping of the right kernel. -/
theorem rightKernel_degreeGrouping_summable (a c q : ℂ)
    (hq : chapterDomain q) :
    Summable (fun p : (ℕ × ℕ) × ℕ =>
      rightKernel a c q p.1.1 p.1.2 p.2) := by
  let e : ((ℕ × ℕ) × ℕ) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := by rintro ⟨⟨j, u⟩, m⟩; rfl
      right_inv := by rintro ⟨j, u, m⟩; rfl }
  have h := e.summable_iff.mpr (rightKernel_summable a c q hq)
  simpa [e, Function.comp_def] using h

noncomputable def leftFiniteTerm (a c q : ℂ) (n s : ℕ) : ℂ :=
  ((-1 : ℂ) ^ s * c ^ s * a ^ (n - s) *
      q ^ Entry_1_6_1.backwardTriangular s) /
    (RNotes.Upstream.finiteQPoch q q s *
      RNotes.Upstream.finiteQPoch q q (n - s))

noncomputable def rightFiniteTerm (a c q : ℂ) (n j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j * (a ^ 2 * q) ^ j * c ^ (n - j) *
      (q ^ 2) ^ Entry_1_6_1.backwardTriangular j) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - j))

theorem leftFiniteTerm_mul_tail_eq_kernel
    (a c q : ℂ) (n s m : ℕ) (hs : s ≤ n) :
    leftFiniteTerm a c q n s *
        q ^ RNotesQseries.triangular n *
        eulerProductTerm q ((a * q) * q ^ n) m =
      leftKernel a c q s m (n - s) := by
  have hn : s + (n - s) = n := by omega
  have hbs := Entry_1_6_1.backwardTriangular_add s
  have hbm := Entry_1_6_1.backwardTriangular_add m
  have hsm := Entry_1_7_1.triangular_add m (n - s)
  have hsn : RNotesQseries.triangular n =
      RNotesQseries.triangular s +
        RNotesQseries.triangular (n - s) + s * (n - s) := by
    calc
      RNotesQseries.triangular n =
          RNotesQseries.triangular (s + (n - s)) := by rw [hn]
      _ = _ := Entry_1_7_1.triangular_add s (n - s)
  have hnm : n * m = (s + (n - s)) * m := by rw [hn]
  have hts := RNotesQseries.two_mul_triangular s
  have hexp :
      Entry_1_6_1.backwardTriangular s +
          RNotesQseries.triangular n +
          (m + n * m) + Entry_1_6_1.backwardTriangular m =
        RNotesQseries.triangular (m + (n - s)) +
          (m + (n - s)) * s + s ^ 2 := by
    rw [hsn, hsm, hnm]
    nlinarith [hbs, hbm, hts]
  have hzpow : ((a * q) * q ^ n) ^ m =
      a ^ m * q ^ (m + n * m) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      a ^ m * q ^ m * q ^ (n * m) =
          a ^ m * (q ^ m * q ^ (n * m)) := by ring
      _ = a ^ m * q ^ (m + n * m) := by rw [← pow_add]
  have hqpow :
      q ^ Entry_1_6_1.backwardTriangular s *
          q ^ RNotesQseries.triangular n *
          q ^ (m + n * m) *
          q ^ Entry_1_6_1.backwardTriangular m =
        q ^ (RNotesQseries.triangular (m + (n - s)) +
          (m + (n - s)) * s + s ^ 2) := by
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
  unfold leftFiniteTerm eulerProductTerm leftKernel
  rw [hzpow]
  calc
    ((-1 : ℂ) ^ s * c ^ s * a ^ (n - s) *
            q ^ Entry_1_6_1.backwardTriangular s) /
          (RNotes.Upstream.finiteQPoch q q s *
            RNotes.Upstream.finiteQPoch q q (n - s)) *
        q ^ RNotesQseries.triangular n *
        ((-1 : ℂ) ^ m * (a ^ m * q ^ (m + n * m)) *
            q ^ Entry_1_6_1.backwardTriangular m /
          RNotes.Upstream.finiteQPoch q q m) =
      ((-1 : ℂ) ^ s * c ^ s * a ^ (n - s) * a ^ m *
          (-1 : ℂ) ^ m) *
        (q ^ Entry_1_6_1.backwardTriangular s *
          q ^ RNotesQseries.triangular n *
          q ^ (m + n * m) *
          q ^ Entry_1_6_1.backwardTriangular m) /
        (RNotes.Upstream.finiteQPoch q q s *
          RNotes.Upstream.finiteQPoch q q m *
          RNotes.Upstream.finiteQPoch q q (n - s)) := by ring
    _ = ((-1 : ℂ) ^ s * c ^ s * a ^ (n - s) * a ^ m *
          (-1 : ℂ) ^ m) *
        q ^ (RNotesQseries.triangular (m + (n - s)) +
          (m + (n - s)) * s + s ^ 2) /
        (RNotes.Upstream.finiteQPoch q q s *
          RNotes.Upstream.finiteQPoch q q m *
          RNotes.Upstream.finiteQPoch q q (n - s)) := by rw [hqpow]
    _ = (-1 : ℂ) ^ s * c ^ s * a ^ (m + (n - s)) *
          (-1 : ℂ) ^ m *
          q ^ (RNotesQseries.triangular (m + (n - s)) +
            (m + (n - s)) * s + s ^ 2) /
        (RNotes.Upstream.finiteQPoch q q s *
          RNotes.Upstream.finiteQPoch q q m *
          RNotes.Upstream.finiteQPoch q q (n - s)) := by
      rw [pow_add]
      ring

theorem rightFiniteTerm_mul_tail_eq_kernel
    (a c q : ℂ) (n j m : ℕ) (hj : j ≤ n) :
    (-1 : ℂ) ^ n * rightFiniteTerm a c q n j *
        q ^ (n ^ 2 + n) *
        eulerProductTerm (q ^ 2) ((c * q) * (q ^ 2) ^ n) m =
      rightKernel a c q j (n - j) m := by
  have hn : j + (n - j) = n := by omega
  have hbj := Entry_1_6_1.backwardTriangular_add j
  have hbm := Entry_1_6_1.backwardTriangular_add m
  have hn_sq : n ^ 2 = (j + (n - j)) ^ 2 := by rw [hn]
  have h2nm : 2 * n * m = 2 * (j + (n - j)) * m := by rw [hn]
  have htj := RNotesQseries.two_mul_triangular j
  have htm := RNotesQseries.two_mul_triangular m
  have hexp :
      j + 2 * Entry_1_6_1.backwardTriangular j +
          (n ^ 2 + n) + (m + 2 * n * m) +
          2 * Entry_1_6_1.backwardTriangular m =
        2 * j ^ 2 + j + ((n - j) + m) ^ 2 +
          2 * j * ((n - j) + m) + (n - j) := by
    rw [hn_sq, h2nm]
    nlinarith [hn, hbj, hbm, htj, htm]
  have hapow : (a ^ 2 * q) ^ j = a ^ (2 * j) * q ^ j := by
    rw [mul_pow, pow_mul]
  have hzpow : ((c * q) * (q ^ 2) ^ n) ^ m =
      c ^ m * q ^ (m + 2 * n * m) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc
      c ^ m * q ^ m * q ^ (2 * (n * m)) =
          c ^ m * (q ^ m * q ^ (2 * (n * m))) := by ring
      _ = c ^ m * q ^ (m + 2 * (n * m)) := by rw [← pow_add]
      _ = c ^ m * q ^ (m + 2 * n * m) := by ring
  have hqpow :
      q ^ j * q ^ (2 * Entry_1_6_1.backwardTriangular j) *
          q ^ (n ^ 2 + n) * q ^ (m + 2 * n * m) *
          q ^ (2 * Entry_1_6_1.backwardTriangular m) =
        q ^ (2 * j ^ 2 + j + ((n - j) + m) ^ 2 +
          2 * j * ((n - j) + m) + (n - j)) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
  have hsign :
      (-1 : ℂ) ^ n * (-1 : ℂ) ^ j * (-1 : ℂ) ^ m =
        (-1 : ℂ) ^ ((n - j) + m) := by
    have hnpow : (-1 : ℂ) ^ n =
        (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n - j) := by
      rw [← pow_add, hn]
    have hj2 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
      norm_num
    rw [hnpow, pow_add]
    calc
      ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (n - j)) *
            (-1 : ℂ) ^ j * (-1 : ℂ) ^ m =
          ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
            ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ m) := by ring
      _ = (-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ m := by rw [hj2, one_mul]
  unfold rightFiniteTerm eulerProductTerm rightKernel
  rw [hapow, hzpow, ← pow_mul, ← pow_mul]
  calc
    (-1 : ℂ) ^ n *
          (((-1 : ℂ) ^ j * (a ^ (2 * j) * q ^ j) * c ^ (n - j) *
              q ^ (2 * Entry_1_6_1.backwardTriangular j)) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - j))) *
          q ^ (n ^ 2 + n) *
          ((-1 : ℂ) ^ m * (c ^ m * q ^ (m + 2 * n * m)) *
              q ^ (2 * Entry_1_6_1.backwardTriangular m) /
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ j * (-1 : ℂ) ^ m) *
          a ^ (2 * j) * (c ^ (n - j) * c ^ m) *
          (q ^ j * q ^ (2 * Entry_1_6_1.backwardTriangular j) *
            q ^ (n ^ 2 + n) * q ^ (m + 2 * n * m) *
            q ^ (2 * Entry_1_6_1.backwardTriangular m)) /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - j) *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) := by ring
    _ = (-1 : ℂ) ^ ((n - j) + m) * a ^ (2 * j) *
          c ^ ((n - j) + m) *
          q ^ (2 * j ^ 2 + j + ((n - j) + m) ^ 2 +
            2 * j * ((n - j) + m) + (n - j)) /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - j) *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) := by
      rw [hsign, ← pow_add, hqpow]
    _ = (-1 : ℂ) ^ ((n - j) + m) * a ^ (2 * j) *
          c ^ ((n - j) + m) *
          q ^ (2 * j ^ 2 + j + ((n - j) + m) ^ 2 +
            2 * j * ((n - j) + m) + (n - j)) /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - j) *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m) := rfl

theorem continuedLeftTerm_eq_antidiagonal (a c q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    continuedLeftTerm a c q n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑' m : ℕ, leftKernel a c q p.1 m p.2 := by
  have hfinite := Entry_1_6_1.finiteConvolution_eq a c q n hq
  have hprefix :
      leftHomogeneousPoch a c q n *
          q ^ RNotesQseries.triangular n /
          RNotes.Upstream.finiteQPoch q q n =
        Entry_1_6_1.finiteConvolution a c q n *
          q ^ RNotesQseries.triangular n := by
    unfold leftHomogeneousPoch
    rw [hfinite]
    ring
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [continuedLeftTerm, hprefix,
    ← eulerProductSeries_eq_product q ((a * q) * q ^ n) hq]
  change Entry_1_6_1.finiteConvolution a c q n *
      q ^ RNotesQseries.triangular n *
      eulerProductSeries q ((a * q) * q ^ n) = _
  change (∑ s ∈ Finset.range (n + 1), leftFiniteTerm a c q n s) *
      q ^ RNotesQseries.triangular n *
      (∑' m : ℕ, eulerProductTerm q ((a * q) * q ^ n) m) = _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  exact leftFiniteTerm_mul_tail_eq_kernel a c q n s m
    (Nat.le_of_lt_succ (Finset.mem_range.mp hs))

theorem continuedRightTerm_eq_antidiagonal (a c q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    continuedRightTerm a c q n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑' m : ℕ, rightKernel a c q p.1 p.2 m := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hfinite := Entry_1_6_1.finiteConvolution_eq
    c (a ^ 2 * q) (q ^ 2) n hq2
  have hprefix :
      (-1 : ℂ) ^ n * rightHomogeneousPoch a c q n *
          q ^ (n ^ 2 + n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
        (-1 : ℂ) ^ n *
          Entry_1_6_1.finiteConvolution c (a ^ 2 * q) (q ^ 2) n *
          q ^ (n ^ 2 + n) := by
    unfold rightHomogeneousPoch
    rw [hfinite]
    ring
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [continuedRightTerm, hprefix,
    ← eulerProductSeries_eq_product (q ^ 2)
      ((c * q) * (q ^ 2) ^ n) hq2]
  change (-1 : ℂ) ^ n *
      Entry_1_6_1.finiteConvolution c (a ^ 2 * q) (q ^ 2) n *
      q ^ (n ^ 2 + n) *
      eulerProductSeries (q ^ 2) ((c * q) * (q ^ 2) ^ n) = _
  change (-1 : ℂ) ^ n *
      (∑ j ∈ Finset.range (n + 1), rightFiniteTerm a c q n j) *
      q ^ (n ^ 2 + n) *
      (∑' m : ℕ,
        eulerProductTerm (q ^ 2) ((c * q) * (q ^ 2) ^ n) m) = _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  exact rightFiniteTerm_mul_tail_eq_kernel a c q n j m
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem continuedLeftSeries_eq_degreeKernelSeries (a c q : ℂ)
    (hq : chapterDomain q) :
    continuedLeftSeries a c q =
      ∑' p : (ℕ × ℕ) × ℕ,
        leftKernel a c q p.1.1 p.2 p.1.2 := by
  have htriple := leftKernel_degreeGrouping_summable a c q hq
  let F : ℕ × ℕ → ℂ := fun p =>
    ∑' m : ℕ, leftKernel a c q p.1 m p.2
  have hiter : HasSum F
      (∑' p : (ℕ × ℕ) × ℕ,
        leftKernel a c q p.1.1 p.2 p.1.2) := by
    exact htriple.hasSum.prod_fiberwise fun p =>
      (htriple.prod_factor p).hasSum
  have hF : Summable F := hiter.summable
  rw [continuedLeftSeries]
  calc
    (∑' n : ℕ, continuedLeftTerm a c q n) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p := by
      exact tsum_congr fun n => continuedLeftTerm_eq_antidiagonal a c q n hq
    _ = ∑' p : ℕ × ℕ, F p :=
      (tsum_prod_eq_tsum_antidiagonal F hF).symm
    _ = ∑' p : (ℕ × ℕ) × ℕ,
        leftKernel a c q p.1.1 p.2 p.1.2 := hiter.tsum_eq

theorem continuedRightSeries_eq_degreeKernelSeries (a c q : ℂ)
    (hq : chapterDomain q) :
    continuedRightSeries a c q =
      ∑' p : (ℕ × ℕ) × ℕ,
        rightKernel a c q p.1.1 p.1.2 p.2 := by
  have htriple := rightKernel_degreeGrouping_summable a c q hq
  let F : ℕ × ℕ → ℂ := fun p =>
    ∑' m : ℕ, rightKernel a c q p.1 p.2 m
  have hiter : HasSum F
      (∑' p : (ℕ × ℕ) × ℕ,
        rightKernel a c q p.1.1 p.1.2 p.2) := by
    exact htriple.hasSum.prod_fiberwise fun p =>
      (htriple.prod_factor p).hasSum
  have hF : Summable F := hiter.summable
  rw [continuedRightSeries]
  calc
    (∑' n : ℕ, continuedRightTerm a c q n) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p := by
      exact tsum_congr fun n => continuedRightTerm_eq_antidiagonal a c q n hq
    _ = ∑' p : ℕ × ℕ, F p :=
      (tsum_prod_eq_tsum_antidiagonal F hF).symm
    _ = ∑' p : (ℕ × ℕ) × ℕ,
        rightKernel a c q p.1.1 p.1.2 p.2 := hiter.tsum_eq

theorem leftDegreeKernelSeries_eq_kernelSeries (a c q : ℂ) :
    (∑' p : (ℕ × ℕ) × ℕ,
        leftKernel a c q p.1.1 p.2 p.1.2) =
      ∑' p : ℕ × (ℕ × ℕ),
        leftKernel a c q p.1 p.2.1 p.2.2 := by
  let e : ((ℕ × ℕ) × ℕ) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1.1, (p.2, p.1.2))
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := by rintro ⟨⟨s, u⟩, m⟩; rfl
      right_inv := by rintro ⟨s, m, u⟩; rfl }
  simpa [e] using e.tsum_eq
    (fun p : ℕ × (ℕ × ℕ) => leftKernel a c q p.1 p.2.1 p.2.2)

theorem rightDegreeKernelSeries_eq_kernelSeries (a c q : ℂ) :
    (∑' p : (ℕ × ℕ) × ℕ,
        rightKernel a c q p.1.1 p.1.2 p.2) =
      ∑' p : ℕ × (ℕ × ℕ),
        rightKernel a c q p.1 p.2.1 p.2.2 := by
  let e : ((ℕ × ℕ) × ℕ) ≃ ℕ × (ℕ × ℕ) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := by rintro ⟨⟨j, u⟩, m⟩; rfl
      right_inv := by rintro ⟨j, u, m⟩; rfl }
  simpa [e] using e.tsum_eq
    (fun p : ℕ × (ℕ × ℕ) => rightKernel a c q p.1 p.2.1 p.2.2)

theorem leftKernelSeries_eq_iterated (a c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × (ℕ × ℕ),
        leftKernel a c q p.1 p.2.1 p.2.2) =
      ∑' s : ℕ, ∑' p : ℕ × ℕ, leftKernel a c q s p.1 p.2 := by
  have hleft := leftKernel_summable a c q hq
  have hleftIter : HasSum
      (fun s : ℕ => ∑' p : ℕ × ℕ, leftKernel a c q s p.1 p.2)
      (∑' p : ℕ × (ℕ × ℕ),
        leftKernel a c q p.1 p.2.1 p.2.2) := by
    exact hleft.hasSum.prod_fiberwise fun s =>
      (hleft.prod_factor s).hasSum
  exact hleftIter.tsum_eq.symm

theorem rightKernelSeries_eq_iterated (a c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × (ℕ × ℕ),
        rightKernel a c q p.1 p.2.1 p.2.2) =
      ∑' j : ℕ, ∑' p : ℕ × ℕ, rightKernel a c q j p.1 p.2 := by
  have hright := rightKernel_summable a c q hq
  have hrightIter : HasSum
      (fun j : ℕ => ∑' p : ℕ × ℕ, rightKernel a c q j p.1 p.2)
      (∑' p : ℕ × (ℕ × ℕ),
        rightKernel a c q p.1 p.2.1 p.2.2) := by
    exact hright.hasSum.prod_fiberwise fun j =>
      (hright.prod_factor j).hasSum
  exact hrightIter.tsum_eq.symm

theorem commonSeries_eq_iterated (a c q : ℂ)
    (hq : chapterDomain q) :
    commonSeries a c q =
      ∑' j : ℕ, ∑' s : ℕ, commonTerm a c q j s := by
  have hcommon := commonTerm_summable a c q hq
  have hcommonIter : HasSum
      (fun j : ℕ => ∑' s : ℕ, commonTerm a c q j s)
      (∑' p : ℕ × ℕ, commonTerm a c q p.1 p.2) := by
    exact hcommon.hasSum.prod_fiberwise fun j =>
      (hcommon.prod_factor j).hasSum
  exact hcommonIter.tsum_eq.symm

theorem commonColumnSeries_eq_commonSeries (a c q : ℂ)
    (hq : chapterDomain q) :
    (∑' s : ℕ, ∑' j : ℕ, commonTerm a c q j s) = commonSeries a c q := by
  have hcommon := commonTerm_summable a c q hq
  have hswap : Summable (fun p : ℕ × ℕ => commonTerm a c q p.2 p.1) :=
    hcommon.prod_symm
  have hswapIter : HasSum
      (fun s : ℕ => ∑' j : ℕ, commonTerm a c q j s)
      (∑' p : ℕ × ℕ, commonTerm a c q p.2 p.1) := by
    exact hswap.hasSum.prod_fiberwise fun s =>
      (hswap.prod_factor s).hasSum
  calc
    (∑' s : ℕ, ∑' j : ℕ, commonTerm a c q j s) =
        ∑' p : ℕ × ℕ, commonTerm a c q p.2 p.1 := hswapIter.tsum_eq
    _ = ∑' p : ℕ × ℕ, commonTerm a c q p.1 p.2 := by
      exact (Equiv.prodComm ℕ ℕ).tsum_eq
        (fun p : ℕ × ℕ => commonTerm a c q p.1 p.2)
    _ = commonSeries a c q := rfl

theorem leftKernelSeries_eq_commonSeries (a c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × (ℕ × ℕ),
        leftKernel a c q p.1 p.2.1 p.2.2) =
      commonSeries a c q := by
  calc
    (∑' p : ℕ × (ℕ × ℕ),
        leftKernel a c q p.1 p.2.1 p.2.2) =
        ∑' s : ℕ, ∑' p : ℕ × ℕ,
          leftKernel a c q s p.1 p.2 :=
      leftKernelSeries_eq_iterated a c q hq
    _ = ∑' s : ℕ, ∑' j : ℕ, commonTerm a c q j s := by
      exact tsum_congr fun s => leftFiber_eq_commonRow a c q s hq
    _ = commonSeries a c q := commonColumnSeries_eq_commonSeries a c q hq

theorem rightKernelSeries_eq_commonSeries (a c q : ℂ)
    (hq : chapterDomain q) :
    (∑' p : ℕ × (ℕ × ℕ),
        rightKernel a c q p.1 p.2.1 p.2.2) = commonSeries a c q := by
  calc
    (∑' p : ℕ × (ℕ × ℕ),
        rightKernel a c q p.1 p.2.1 p.2.2) =
        ∑' j : ℕ, ∑' p : ℕ × ℕ,
          rightKernel a c q j p.1 p.2 :=
      rightKernelSeries_eq_iterated a c q hq
    _ = ∑' j : ℕ, ∑' s : ℕ, commonTerm a c q j s := by
      exact tsum_congr fun j => rightFiber_eq_commonColumn a c q j hq
    _ = commonSeries a c q := (commonSeries_eq_iterated a c q hq).symm

/-! ## Corrected identity and bridges to the source -/

/-- The elementary coefficient proof of the everywhere-defined product-tail
continuation of Entry 1.7.3. -/
theorem correctedIdentity (a c q : ℂ) (hq : chapterDomain q) :
    correctedStatement a c q := by
  rw [correctedStatement]
  calc
    continuedLeftSeries a c q =
        ∑' p : (ℕ × ℕ) × ℕ,
          leftKernel a c q p.1.1 p.2 p.1.2 :=
      continuedLeftSeries_eq_degreeKernelSeries a c q hq
    _ = ∑' p : ℕ × (ℕ × ℕ),
          leftKernel a c q p.1 p.2.1 p.2.2 :=
      leftDegreeKernelSeries_eq_kernelSeries a c q
    _ = commonSeries a c q := leftKernelSeries_eq_commonSeries a c q hq
    _ = ∑' p : ℕ × (ℕ × ℕ),
          rightKernel a c q p.1 p.2.1 p.2.2 :=
      (rightKernelSeries_eq_commonSeries a c q hq).symm
    _ = ∑' p : (ℕ × ℕ) × ℕ,
          rightKernel a c q p.1.1 p.1.2 p.2 :=
      (rightDegreeKernelSeries_eq_kernelSeries a c q).symm
    _ = continuedRightSeries a c q :=
      (continuedRightSeries_eq_degreeKernelSeries a c q hq).symm

theorem product_mul_literalLeftSeries (a c q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0)
    (hden : LeftDenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) q * literalLeftSeries a c q =
      continuedLeftSeries a c q := by
  rw [literalLeftSeries, continuedLeftSeries, ← tsum_mul_left]
  exact tsum_congr fun n =>
    product_mul_literalLeftTerm_eq_continuedLeftTerm a c q n hq ha hden

theorem product_mul_literalRightSeries (a c q : ℂ)
    (hq : chapterDomain q) (hc : c ≠ 0)
    (hden : RightDenominatorAdmissible c q) :
    qPochhammerInfinity (c * q) (q ^ 2) * literalRightSeries a c q =
      continuedRightSeries a c q := by
  rw [literalRightSeries, continuedRightSeries, ← tsum_mul_left]
  exact tsum_congr fun n =>
    product_mul_literalRightTerm_eq_continuedRightTerm a c q n hq hc hden

/-- On the regular quotient locus, multiplication by the two outside
products recovers exactly the two polynomial product-tail series. -/
theorem relationToSource (a c q : ℂ) (hq : chapterDomain q)
    (hadm : LiteralAdmissible a c q) :
    qPochhammerInfinity (a * q) q * literalLeftSeries a c q =
        continuedLeftSeries a c q ∧
      qPochhammerInfinity (c * q) (q ^ 2) * literalRightSeries a c q =
        continuedRightSeries a c q := by
  exact ⟨product_mul_literalLeftSeries a c q hq hadm.1 hadm.2.2.1,
    product_mul_literalRightSeries a c q hq hadm.2.1 hadm.2.2.2⟩

/-- Wherever all quotients printed by the source are defined, the corrected
identity is precisely Entry 1.7.3. -/
theorem regularLocusIdentity (a c q : ℂ) (hq : chapterDomain q)
    (hadm : LiteralAdmissible a c q) : literalStatement a c q := by
  have hcorrected := correctedIdentity a c q hq
  rw [correctedStatement] at hcorrected
  have hleft := product_mul_literalLeftSeries a c q hq
    hadm.1 hadm.2.2.1
  have hright := product_mul_literalRightSeries a c q hq
    hadm.2.1 hadm.2.2.2
  have hproduct : qPochhammerInfinity (a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q) q hq hadm.2.2.1
  rw [literalStatement]
  apply mul_left_cancel₀ hproduct
  calc
    qPochhammerInfinity (a * q) q * literalLeftSeries a c q =
        continuedLeftSeries a c q := hleft
    _ = continuedRightSeries a c q := hcorrected
    _ = qPochhammerInfinity (c * q) (q ^ 2) *
          literalRightSeries a c q := hright.symm
    _ = qPochhammerInfinity (a * q) q *
          (qPochhammerInfinity (c * q) (q ^ 2) /
            qPochhammerInfinity (a * q) q * literalRightSeries a c q) := by
      field_simp [hproduct, mul_comm]

end RNotes.PartII.Chapter01.Entry_1_7_3


