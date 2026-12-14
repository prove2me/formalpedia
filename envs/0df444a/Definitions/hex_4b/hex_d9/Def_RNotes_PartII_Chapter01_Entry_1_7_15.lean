-- Prove2me | Definitions.hex_4b.hex_d9.Def_RNotes_PartII_Chapter01_Entry_1_7_15
-- name    : RNotes_PartII_Chapter01_Entry_1_7_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:49:36.987866+00:00
-- url     : https://prove2.me/theorems/4bd9a281-825d-5d1b-be33-8af711fef28f
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_15
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_15 of the rnote repository at d8d674d3.

import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Mathlib.RingTheory.MvPowerSeries.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.15

Entry 1.7.15, notebook page 28 and printed page 39, introduces

    phi(a,q) = sum n>=0 a^n q^(n^2)/(q;q)_n

and asserts

    phi(a,q) phi(b,1/q)
      = sum n>=0 (b/(a*q^n);1/q)_n a^n q^(n^2)/(q;q)_n.

The source explicitly warns that this is only a formal power-series identity
in `a` and `b`: no complex value of `q` makes all three displayed analytic
series converge.  We therefore work in the bivariate formal power-series ring
`MvPowerSeries (Fin 2) ℂ`.  The two variables occupy coordinates `0` and
`1`, while `q` remains a coefficient parameter.

The apparent divisions by `a` on the right are removed before the series is
formed.  The `n`th numerator has the homogeneous continuation

    (-1)^n q^(-n(n-1)/2) product r<n, (b-a*q^(n+r)).

Expanding this finite product by the finite q-binomial theorem gives exactly
the coefficient computed by multiplying the two axis-supported `phi` series.
This formal coefficient proof follows equations (1.7.21)--(1.7.22) in the
book and deliberately introduces no analytic `tsum` or convergence claim.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_15

open RNotes
open scoped BigOperators

/-! ## Bivariate coordinates and axis-supported formal series

The first layer supplies a small reusable model for multiplying a series in
`a` by a series in `b`.  Since the two supports lie on different coordinate
axes, the coefficient of `a^j b^k` has one and only one nonzero convolution
term.  Proving this directly prevents analytic summation from entering a
purely formal argument.
-/

/-- The bidegree of the monomial `a^j b^k`.  Coordinate `0` records the
power of `a`, and coordinate `1` records the power of `b`. -/
noncomputable def bidegree (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

/-- Reading coordinate `0` of `bidegree j k` recovers the exponent `j` of
`a`.  This is the first coordinate calculation used in coefficient
extensionality below. -/
@[simp]
theorem bidegree_apply_zero (j k : ℕ) : bidegree j k 0 = j := by
  simp [bidegree]

/-- Reading coordinate `1` of `bidegree j k` recovers the exponent `k` of
`b`.  Together with `bidegree_apply_zero`, this identifies every bivariate
monomial with a pair of natural exponents. -/
@[simp]
theorem bidegree_apply_one (j k : ℕ) : bidegree j k 1 = k := by
  simp [bidegree]

/-- Every bidegree is recovered from its two coordinates.  This is the
two-variable specialization of extensionality for finitely supported
exponent vectors. -/
theorem bidegree_coordinates (d : Fin 2 →₀ ℕ) :
    bidegree (d 0) (d 1) = d := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp

/-- Embed a coefficient sequence as a formal series supported on the
`a`-axis.  The coefficient at `a^j b^k` is zero unless `k=0`. -/
def aAxisSeries (f : ℕ → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d => if d 1 = 0 then f (d 0) else 0

/-- Embed a coefficient sequence as a formal series supported on the
`b`-axis.  The coefficient at `a^j b^k` is zero unless `j=0`. -/
def bAxisSeries (f : ℕ → ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d => if d 0 = 0 then f (d 1) else 0

/-- The coefficient formula for an `a`-axis series at `a^j b^k`.  It makes
the support condition explicit and is used to eliminate all but one term in
the multiplication convolution. -/
@[simp]
theorem coeff_aAxisSeries_bidegree (f : ℕ → ℂ) (j k : ℕ) :
    MvPowerSeries.coeff (bidegree j k) (aAxisSeries f) =
      if k = 0 then f j else 0 := by
  simp [MvPowerSeries.coeff_apply, aAxisSeries]

/-- The coefficient formula for a `b`-axis series at `a^j b^k`.  It is the
coordinate-swapped companion of `coeff_aAxisSeries_bidegree`. -/
@[simp]
theorem coeff_bAxisSeries_bidegree (f : ℕ → ℂ) (j k : ℕ) :
    MvPowerSeries.coeff (bidegree j k) (bAxisSeries f) =
      if j = 0 then f k else 0 := by
  simp [MvPowerSeries.coeff_apply, bAxisSeries]

/-- Multiplying axis-supported series is the external product of their
coefficient sequences: the coefficient of `a^j b^k` is `f j * g k`.
The proof collapses the multivariate antidiagonal to its unique potentially
nonzero pair `(a^j,b^k)`. -/
theorem coeff_aAxisSeries_mul_bAxisSeries
    (f g : ℕ → ℂ) (j k : ℕ) :
    MvPowerSeries.coeff (bidegree j k)
        (aAxisSeries f * bAxisSeries g) = f j * g k := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let target : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
    (Finsupp.single 0 j, Finsupp.single 1 k)
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (bidegree j k),
      (MvPowerSeries.coeff p.1 (aAxisSeries f) *
        MvPowerSeries.coeff p.2 (bAxisSeries g) : ℂ)) = f j * g k
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (bidegree j k),
        (MvPowerSeries.coeff p.1 (aAxisSeries f) *
          MvPowerSeries.coeff p.2 (bAxisSeries g) : ℂ)) =
        MvPowerSeries.coeff target.1 (aAxisSeries f) *
          MvPowerSeries.coeff target.2 (bAxisSeries g) := by
      refine Finset.sum_eq_single
        (s := Finset.HasAntidiagonal.antidiagonal (bidegree j k))
        (f := fun p =>
          (MvPowerSeries.coeff p.1 (aAxisSeries f) *
            MvPowerSeries.coeff p.2 (bAxisSeries g) : ℂ)) target ?_ ?_
      · intro p hp hpt
        by_contra hnonzero
        have haCoeff :
            MvPowerSeries.coeff p.1 (aAxisSeries f) ≠ 0 :=
          left_ne_zero_of_mul hnonzero
        have hbCoeff :
            MvPowerSeries.coeff p.2 (bAxisSeries g) ≠ 0 :=
          right_ne_zero_of_mul hnonzero
        have ha : p.1 1 = 0 := by
          by_contra h
          apply haCoeff
          simp [MvPowerSeries.coeff_apply, aAxisSeries, h]
        have hb : p.2 0 = 0 := by
          by_contra h
          apply hbCoeff
          simp [MvPowerSeries.coeff_apply, bAxisSeries, h]
        have hadd : p.1 + p.2 = bidegree j k :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hzero := DFunLike.congr_fun hadd 0
        have hone := DFunLike.congr_fun hadd 1
        have haj : p.1 0 = j := by
          simp only [Finsupp.add_apply, bidegree_apply_zero] at hzero
          omega
        have hbk : p.2 1 = k := by
          simp only [Finsupp.add_apply, bidegree_apply_one] at hone
          omega
        apply hpt
        apply Prod.ext
        · apply Finsupp.ext
          intro i
          fin_cases i
          · simpa [target] using haj
          · simpa [target] using ha
        · apply Finsupp.ext
          intro i
          fin_cases i
          · simpa [target] using hb
          · simpa [target] using hbk
      · intro hnot
        exfalso
        apply hnot
        apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        simp [target, bidegree]
    _ = f j * g k := by
      simp [target, MvPowerSeries.coeff_apply, aAxisSeries, bAxisSeries]

/-! ## The two formal phi factors

The source's warning about divergence means that `q` is not an analytic
variable here.  It is a coefficient parameter.  We only exclude values for
which one of the finite Euler denominators used by a coefficient vanishes.
The following normalization rewrites the second factor from base `q⁻¹` to
base `q`, exactly as in equation (1.7.21).
-/

/-- Coefficient-level admissibility for Entry 1.7.15.  The first condition
allows negative powers of `q`; the second makes every displayed coefficient
with denominator `(q;q)_n` meaningful.  No norm or convergence hypothesis is
present because the theorem is purely formal in `a` and `b`. -/
def CoefficientAdmissible (q : ℂ) : Prop :=
  q ≠ 0 ∧ ∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0

/-- The coefficient of `a^n` in the source's `phi(a,q)`.  This definition
records the square exponent and the finite Euler denominator literally. -/
noncomputable def phiCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2) / RNotes.Upstream.finiteQPoch q q n

/-- The literal coefficient of `b^n` in `phi(b,1/q)`, before rewriting the
inverse-base q-Pochhammer symbol. -/
noncomputable def inversePhiCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  (q⁻¹) ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q⁻¹ q⁻¹ n

/-- The coefficient of `b^n` after rewriting equation (1.7.21) over the
base `q`.  The backward triangular exponent is represented by an inverse
power, avoiding subtraction in natural-number exponents. -/
noncomputable def normalizedInversePhiCoefficient (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ /
    RNotes.Upstream.finiteQPoch q q n

/-- The first formal factor `phi(a,q)`, embedded on the `a`-axis of the
bivariate power-series ring. -/
noncomputable def formalPhiA (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  aAxisSeries (phiCoefficient q)

/-- The second formal factor `phi(b,1/q)`, embedded on the `b`-axis using
the inverse-base coefficient exactly as printed. -/
noncomputable def formalPhiBInv (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  bAxisSeries (inversePhiCoefficient q)

/-- The normalized version of `formalPhiBInv`, with every coefficient
written over `(q;q)_n` as in the double sum (1.7.21). -/
noncomputable def normalizedFormalPhiBInv (q : ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  bAxisSeries (normalizedInversePhiCoefficient q)

/-- A single inverse-base q-Pochhammer factor separates into a negative
power of `q` and its corresponding positive-base factor.  This elementary
identity drives the induction for the full finite product. -/
theorem inverseBaseFactor (q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    1 - q⁻¹ * (q⁻¹) ^ n =
      (-1 : ℂ) * (q ^ (n + 1))⁻¹ * (1 - q * q ^ n) := by
  rw [inv_pow]
  field_simp [hq]
  ring

/-- Reversing the base in a finite q-Pochhammer product contributes the
sign `(-1)^n` and the negative forward-triangular power of `q`.  The proof
adjoins one factor at a time using `inverseBaseFactor`; it is the finite
algebra behind the source's passage to equation (1.7.21). -/
theorem finiteQPoch_inverse_base (q : ℂ) (n : ℕ) (hq : q ≠ 0) :
    RNotes.Upstream.finiteQPoch q⁻¹ q⁻¹ n =
      (-1 : ℂ) ^ n *
        (q ^ RNotesQseries.triangular n)⁻¹ *
          RNotes.Upstream.finiteQPoch q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih,
        inverseBaseFactor q n hq, pow_succ]
      rw [RNotesQseries.triangular_succ, pow_add, mul_inv]
      have hpower : q ^ (RNotesQseries.triangular n + n.succ) =
          q ^ RNotesQseries.triangular n * q ^ n * q := by
        rw [pow_add, pow_succ]
        ring
      rw [hpower]
      simp only [mul_inv]
      ring

/-- The forward and backward triangular exponents partition the square:
`n(n+1)/2 + n(n-1)/2 = n²`.  This arithmetic identity accounts for the
exponent left after normalizing the inverse-base phi coefficient. -/
theorem triangular_add_backwardTriangular (n : ℕ) :
    RNotesQseries.triangular n +
        Entry_1_6_1.backwardTriangular n = n ^ 2 := by
  have hforward := RNotesQseries.two_mul_triangular n
  have hshift := Entry_1_6_1.backwardTriangular_add n
  nlinarith

/-- Under the necessary nonzero-base assumption, the literal coefficient of
`phi(b,1/q)` equals its equation-(1.7.21) normalization.  The proof combines
the inverse-base finite-product identity with the decomposition of `n²` into
forward and backward triangular exponents. -/
theorem inversePhiCoefficient_eq_normalized (q : ℂ) (n : ℕ)
    (hq : q ≠ 0) :
    inversePhiCoefficient q n = normalizedInversePhiCoefficient q n := by
  rw [inversePhiCoefficient, normalizedInversePhiCoefficient,
    finiteQPoch_inverse_base q n hq]
  have hsign : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hqForward : q ^ RNotesQseries.triangular n ≠ 0 :=
    pow_ne_zero _ hq
  have hqBackward : q ^ Entry_1_6_1.backwardTriangular n ≠ 0 :=
    pow_ne_zero _ hq
  rw [show n ^ 2 = RNotesQseries.triangular n +
      Entry_1_6_1.backwardTriangular n by
        symm
        exact triangular_add_backwardTriangular n,
    inv_pow, pow_add, mul_inv]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  have hsignInv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← inv_pow]
    norm_num
  rw [hsignInv]
  calc
    (q ^ RNotesQseries.triangular n)⁻¹ *
          (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
          ((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹) =
        ((q ^ RNotesQseries.triangular n)⁻¹ *
            q ^ RNotesQseries.triangular n) *
          (-1 : ℂ) ^ n *
          (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
          (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by ring
    _ = (-1 : ℂ) ^ n *
          (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
          (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by
      rw [inv_mul_cancel₀ hqForward]
      ring

/-- Coefficientwise normalization of the entire second formal phi factor.
This is the formal-power-series version of the source's first rewriting step,
with no convergence statement hidden in the equality. -/
theorem formalPhiBInv_eq_normalized (q : ℂ) (hq : q ≠ 0) :
    formalPhiBInv q = normalizedFormalPhiBInv q := by
  apply MvPowerSeries.ext
  intro d
  simp only [formalPhiBInv, normalizedFormalPhiBInv,
    MvPowerSeries.coeff_apply, bAxisSeries]
  split_ifs
  · exact inversePhiCoefficient_eq_normalized q (d 1) hq
  · rfl

/-! ## Homogenizing and expanding the printed right-hand side

The printed factor `(b/(a*q^n);1/q)_n a^n q^(n^2)` is undefined at `a=0`.
Writing `x=a*q^n` first turns it into
`(b/x;1/q)_n x^n`; reversing the finite product then yields a homogeneous
polynomial in `a` and `b`.  This is a removable algebraic singularity, not an
analytic continuation.
-/

/-- The denominator-free homogeneous continuation of the `n`th numerator on
the source's right-hand side.  Its finite product is polynomial in `a,b`, and
the prefactor records the sign and backward-triangular power introduced when
the base is changed from `q⁻¹` to `q`. -/
noncomputable def homogeneousNumerator (q a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
    Entry_1_6_1.affinePochhammer b (a * q ^ n) q n

/-- The homogeneous `n`th summand after division by `(q;q)_n`.  Each such
summand is a finite polynomial, so it may be used coefficientwise without
assigning a convergent value to the outer infinite sum. -/
noncomputable def homogeneousRightTerm (q a b : ℂ) (n : ℕ) : ℂ :=
  homogeneousNumerator q a b n /
    RNotes.Upstream.finiteQPoch q q n

/-- Reversing an affine finite q-product changes
`∏(x-b*q⁻ʳ)` into `∏(b-x*qʳ)`, with the accumulated factor
`(-1)^n q^(-n(n-1)/2)`.  The induction exposes the exact elementary
factorization responsible for the source's homogeneous numerator. -/
theorem affinePochhammer_inverse_base (q x b : ℂ) (n : ℕ)
    (hq : q ≠ 0) :
    Entry_1_6_1.affinePochhammer x b q⁻¹ n =
      (-1 : ℂ) ^ n *
        (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
          Entry_1_6_1.affinePochhammer b x q n := by
  induction n with
  | zero =>
      simp [Entry_1_6_1.affinePochhammer,
        Entry_1_6_1.backwardTriangular]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ,
        Entry_1_6_1.affinePochhammer_succ, ih, pow_succ]
      have hback : Entry_1_6_1.backwardTriangular (n + 1) =
          Entry_1_6_1.backwardTriangular n + n := by
        have hprev := Entry_1_6_1.backwardTriangular_add n
        have hnext := Entry_1_6_1.backwardTriangular_add (n + 1)
        have htri := RNotesQseries.triangular_succ n
        change RNotesQseries.triangular (n + 1) =
          RNotesQseries.triangular n + (n + 1) at htri
        omega
      rw [hback, pow_add, mul_inv, inv_pow]
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
      field_simp [hqn]
      ring

/-- Away from the apparent pole `a=0`, the homogeneous numerator is exactly
the literal source numerator
`(b/(a*q^n);1/q)_n a^n q^(n^2)`.  Thus the polynomial definition changes
only the representation and supplies the removable value at `a=0`. -/
theorem homogeneousNumerator_eq_source (q a b : ℂ) (n : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) :
    homogeneousNumerator q a b n =
      RNotes.Upstream.finiteQPoch (b / (a * q ^ n)) q⁻¹ n *
        a ^ n * q ^ (n ^ 2) := by
  have hscale : a * q ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero n hq)
  rw [homogeneousNumerator,
    ← affinePochhammer_inverse_base q (a * q ^ n) b n hq,
    Entry_1_6_1.affinePochhammer_eq_scaled _ _ _ _ hscale]
  rw [mul_pow, ← pow_mul]
  simp only [pow_two]
  ring

/-- The scalar multiplying `a^j b^(n-j)` after the homogeneous `n`th
numerator is expanded by the finite q-binomial theorem.  The definition keeps
the total degree `n` explicit, matching the intermediate sum (1.7.22). -/
noncomputable def expandedCoefficient (q : ℂ) (n j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n * (q ^ Entry_1_6_1.backwardTriangular n)⁻¹ *
      (RNotes.Upstream.gaussianBinomial q n j *
        q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
          q ^ (n * j))) /
    RNotes.Upstream.finiteQPoch q q n

/-- Expanding one homogeneous right-hand summand gives the finite
antidiagonal in equation (1.7.22).  The only imported mathematical ingredient
is the audited homogeneous finite q-binomial theorem from Entry 1.6.1; the
remaining step distributes `(a*q^n)^j` into its `a` and `q` powers. -/
theorem homogeneousRightTerm_eq_sum (q a b : ℂ) (n : ℕ) :
    homogeneousRightTerm q a b n =
      ∑ j ∈ Finset.range (n + 1),
        expandedCoefficient q n j * a ^ j * b ^ (n - j) := by
  rw [homogeneousRightTerm, homogeneousNumerator,
    ← Entry_1_6_1.affineGaussianSum_eq b (a * q ^ n) q n]
  unfold Entry_1_6_1.affineGaussianSum expandedCoefficient
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, pow_mul]
  ring

/-- The formal right-hand side of Entry 1.7.15.  Its coefficient at
`a^j b^k` is read from total degree `n=j+k` in the finite expansion above.
This coefficient-first definition is the rigorous meaning of the source's
divergent outer sum. -/
noncomputable def formalRight (q : ℂ) : MvPowerSeries (Fin 2) ℂ :=
  fun d => expandedCoefficient q (d 0 + d 1) (d 0)

/-- At bidegree `(j,k)`, `formalRight` selects the `j`th term of total degree
`j+k`.  This bookkeeping lemma connects the finite expansion (1.7.22) to the
coefficientwise formal-power-series statement. -/
@[simp]
theorem coeff_formalRight_bidegree (q : ℂ) (j k : ℕ) :
    MvPowerSeries.coeff (bidegree j k) (formalRight q) =
      expandedCoefficient q (j + k) j := by
  simp [MvPowerSeries.coeff_apply, formalRight]

/-! ## Coefficient comparison

It remains to identify one coefficient in the finite expansion with the
corresponding coefficient in the product of the two phi factors.  Two
elementary identities do all the work: the backward triangular number of a
sum contains the rectangle `j*k`, and the two signs indexed by `j` cancel.
The finite Gaussian product formula then converts the total-degree Euler
denominator into the two separate denominators.
-/

/-- Backward triangular numbers satisfy
`B(j+k)=B(j)+B(k)+j*k`.  Geometrically, the pairs chosen from a disjoint union
are the pairs in each block together with the cross-block rectangle. -/
theorem backwardTriangular_add_two (j k : ℕ) :
    Entry_1_6_1.backwardTriangular (j + k) =
      Entry_1_6_1.backwardTriangular j +
        Entry_1_6_1.backwardTriangular k + j * k := by
  have hjForward := RNotesQseries.two_mul_triangular j
  have hkForward := RNotesQseries.two_mul_triangular k
  have hjkForward := RNotesQseries.two_mul_triangular (j + k)
  have hjShift := Entry_1_6_1.backwardTriangular_add j
  have hkShift := Entry_1_6_1.backwardTriangular_add k
  have hjkShift := Entry_1_6_1.backwardTriangular_add (j + k)
  nlinarith

/-- The powers of `q` on the two sides of the coefficient comparison agree
after negative exponents are cleared.  This is the exponent bookkeeping in
the replacement `n=j+k` made below equation (1.7.22). -/
theorem coefficientPowerBalance (q : ℂ) (j k : ℕ) :
    q ^ Entry_1_6_1.backwardTriangular j * q ^ ((j + k) * j) *
        q ^ Entry_1_6_1.backwardTriangular k =
      q ^ (j ^ 2) * q ^ Entry_1_6_1.backwardTriangular (j + k) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  rw [backwardTriangular_add_two]
  ring

/-- The two occurrences of the sign indexed by `j` cancel, leaving the sign
indexed by `k`.  Isolating this parity fact keeps the main coefficient proof
independent of a case split on even and odd indices. -/
theorem coefficientSignBalance (j k : ℕ) :
    (-1 : ℂ) ^ (j + k) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ k := by
  rw [pow_add]
  calc
    (-1 : ℂ) ^ j * (-1 : ℂ) ^ k * (-1 : ℂ) ^ j =
        ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ k := by ring
    _ = (-1 : ℂ) ^ k := by
      rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
      norm_num

/-- The scalar from the `j`th term of total degree `j+k` equals the product
of the `a^j` coefficient of `phi(a,q)` and the normalized `b^k` coefficient
of `phi(b,1/q)`.  The Gaussian-binomial product formula performs the finite
denominator cancellation; `coefficientPowerBalance` and
`coefficientSignBalance` perform the remaining elementary bookkeeping. -/
theorem expandedCoefficient_eq_productCoefficient
    (q : ℂ) (j k : ℕ) (hq : CoefficientAdmissible q) :
    expandedCoefficient q (j + k) j =
      phiCoefficient q j * normalizedInversePhiCoefficient q k := by
  have hq0 : q ≠ 0 := hq.1
  have hjDen := hq.2 j
  have hkDen := hq.2 k
  have hjkDen := hq.2 (j + k)
  have hgauss :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
      q (j + k) j (by omega)
  have hgauss' :
      RNotes.Upstream.gaussianBinomial q (j + k) j *
          RNotes.Upstream.finiteQPoch q q j *
          RNotes.Upstream.finiteQPoch q q k =
        RNotes.Upstream.finiteQPoch q q (j + k) := by
    simpa only [Nat.add_sub_cancel_left,
      RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hgaussRatio :
      RNotes.Upstream.gaussianBinomial q (j + k) j /
          RNotes.Upstream.finiteQPoch q q (j + k) =
        1 / (RNotes.Upstream.finiteQPoch q q j *
          RNotes.Upstream.finiteQPoch q q k) := by
    field_simp [hjDen, hkDen, hjkDen]
    linear_combination hgauss'
  have hscalar :
      (-1 : ℂ) ^ (j + k) *
          (q ^ Entry_1_6_1.backwardTriangular (j + k))⁻¹ *
          q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
          q ^ ((j + k) * j) =
        q ^ (j ^ 2) * (-1 : ℂ) ^ k *
          (q ^ Entry_1_6_1.backwardTriangular k)⁻¹ := by
    have hjkPower : q ^ Entry_1_6_1.backwardTriangular (j + k) ≠ 0 :=
      pow_ne_zero _ hq0
    have hkPower : q ^ Entry_1_6_1.backwardTriangular k ≠ 0 :=
      pow_ne_zero _ hq0
    calc
      (-1 : ℂ) ^ (j + k) *
            (q ^ Entry_1_6_1.backwardTriangular (j + k))⁻¹ *
            q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
            q ^ ((j + k) * j) =
          (((-1 : ℂ) ^ (j + k) *
              q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
              q ^ ((j + k) * j)) /
            q ^ Entry_1_6_1.backwardTriangular (j + k)) := by
        simp only [div_eq_mul_inv]
        ring
      _ = ((q ^ (j ^ 2) * (-1 : ℂ) ^ k) /
            q ^ Entry_1_6_1.backwardTriangular k) := by
        apply (div_eq_div_iff hjkPower hkPower).2
        calc
          ((-1 : ℂ) ^ (j + k) *
                q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
                q ^ ((j + k) * j)) *
              q ^ Entry_1_6_1.backwardTriangular k =
            ((-1 : ℂ) ^ (j + k) * (-1 : ℂ) ^ j) *
              (q ^ Entry_1_6_1.backwardTriangular j *
                q ^ ((j + k) * j) *
                  q ^ Entry_1_6_1.backwardTriangular k) := by ring
          _ = (-1 : ℂ) ^ k *
              (q ^ (j ^ 2) *
                q ^ Entry_1_6_1.backwardTriangular (j + k)) := by
            rw [coefficientSignBalance, coefficientPowerBalance]
          _ = (q ^ (j ^ 2) * (-1 : ℂ) ^ k) *
              q ^ Entry_1_6_1.backwardTriangular (j + k) := by ring
      _ = q ^ (j ^ 2) * (-1 : ℂ) ^ k *
            (q ^ Entry_1_6_1.backwardTriangular k)⁻¹ := by
        simp only [div_eq_mul_inv]
  unfold expandedCoefficient phiCoefficient normalizedInversePhiCoefficient
  calc
    (((-1 : ℂ) ^ (j + k) *
          (q ^ Entry_1_6_1.backwardTriangular (j + k))⁻¹ *
          (RNotes.Upstream.gaussianBinomial q (j + k) j *
            q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
              q ^ ((j + k) * j))) /
        RNotes.Upstream.finiteQPoch q q (j + k)) =
      ((-1 : ℂ) ^ (j + k) *
          (q ^ Entry_1_6_1.backwardTriangular (j + k))⁻¹ *
          q ^ Entry_1_6_1.backwardTriangular j * (-1 : ℂ) ^ j *
          q ^ ((j + k) * j)) *
        (RNotes.Upstream.gaussianBinomial q (j + k) j /
          RNotes.Upstream.finiteQPoch q q (j + k)) := by ring
    _ = (q ^ (j ^ 2) * (-1 : ℂ) ^ k *
          (q ^ Entry_1_6_1.backwardTriangular k)⁻¹) *
        (1 / (RNotes.Upstream.finiteQPoch q q j *
          RNotes.Upstream.finiteQPoch q q k)) := by
      rw [hscalar, hgaussRatio]
    _ = (q ^ (j ^ 2) / RNotes.Upstream.finiteQPoch q q j) *
        (((-1 : ℂ) ^ k *
          (q ^ Entry_1_6_1.backwardTriangular k)⁻¹) /
            RNotes.Upstream.finiteQPoch q q k) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-! ## Entry 1.7.15 as a formal-power-series identity -/

/-- The source statement interpreted in the bivariate formal-power-series
ring.  The left side uses the literal inverse-base definition of
`phi(b,1/q)`; the right side is the coefficientwise meaning of the
homogenized source sum. -/
def statement (q : ℂ) : Prop :=
  formalPhiA q * formalPhiBInv q = formalRight q

/-- The coefficient of `a^j b^k` in the product of the two literal phi
factors has the normal form displayed in equation (1.7.21).  Axis support
reduces multiplication to one scalar product, and inverse-base normalization
then rewrites its second factor. -/
theorem coeff_formalPhi_product (q : ℂ) (j k : ℕ) (hq : q ≠ 0) :
    MvPowerSeries.coeff (bidegree j k)
        (formalPhiA q * formalPhiBInv q) =
      phiCoefficient q j * normalizedInversePhiCoefficient q k := by
  rw [formalPhiBInv_eq_normalized q hq]
  exact coeff_aAxisSeries_mul_bAxisSeries
    (phiCoefficient q) (normalizedInversePhiCoefficient q) j k

/-- Source-fidelity certificate for Entry 1.7.15.  Its three components
record precisely the source route: equation (1.7.21) normalizes
`phi(b,1/q)`; away from the removable pole `a=0`, the homogeneous numerator
is the printed quotient numerator; and equation (1.7.22) is the finite
q-binomial expansion of each homogeneous term.  None of these equalities
assigns an analytic value to a divergent outer series. -/
theorem relationToSource (q : ℂ) (hq : CoefficientAdmissible q) :
    formalPhiBInv q = normalizedFormalPhiBInv q ∧
      (∀ a b : ℂ, ∀ n : ℕ, a ≠ 0 →
        homogeneousNumerator q a b n =
          RNotes.Upstream.finiteQPoch (b / (a * q ^ n)) q⁻¹ n *
            a ^ n * q ^ (n ^ 2)) ∧
      (∀ a b : ℂ, ∀ n : ℕ,
        homogeneousRightTerm q a b n =
          ∑ j ∈ Finset.range (n + 1),
            expandedCoefficient q n j * a ^ j * b ^ (n - j)) := by
  refine ⟨formalPhiBInv_eq_normalized q hq.1, ?_, ?_⟩
  · intro a b n ha
    exact homogeneousNumerator_eq_source q a b n hq.1 ha
  · intro a b n
    exact homogeneousRightTerm_eq_sum q a b n

/-- Entry 1.7.15, proved exactly at the level asserted by the book: an
identity of formal power series in `a` and `b`.  At bidegree `(j,k)`, the left
coefficient is equation (1.7.21), the right coefficient is the `j`th term of
total degree `j+k` in equation (1.7.22), and
`expandedCoefficient_eq_productCoefficient` identifies them by the finite
q-binomial theorem. -/
theorem identity (q : ℂ) (hq : CoefficientAdmissible q) : statement q := by
  rw [statement]
  apply MvPowerSeries.ext
  intro d
  rw [← bidegree_coordinates d,
    coeff_formalPhi_product q (d 0) (d 1) hq.1,
    coeff_formalRight_bidegree]
  exact (expandedCoefficient_eq_productCoefficient q (d 0) (d 1) hq).symm

end RNotes.PartII.Chapter01.Entry_1_7_15


