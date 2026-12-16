-- Prove2me | Definitions.hex_51.hex_4f.Def_RNotes_PartII_Chapter01_Entry_1_7_20
-- name    : RNotes_PartII_Chapter01_Entry_1_7_20
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:28:34.623212+00:00
-- url     : https://prove2.me/theorems/514f7776-5a6c-599e-b426-3a7aca997c01
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_20
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_20` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_20 of the rnote repository at ff7e780a.

import Definitions.hex_4b.hex_93.Def_RNotes_PartII_Chapter01_Entry_1_7_19

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.7.20

Entry 1.7.20, notebook page 57 and printed page 42, fixes nonnegative
integers `m,n` and defines

    phi(a) = sum j>=0 a^j q^(m*j^2+n*j)/(q;q)_j,
    psi(a) = phi(a*q)/phi(a).

It first proves the contiguous relation

    phi(a) = phi(a*q) + a*q^(m+n)*phi(a*q^(2*m)),

and then divides by `phi(a)`.  The quotient between the first and last
`phi` values telescopes into the product of the `2*m` consecutive `psi`
values.

The printed statement suppresses two analytic qualifications.  If `m=0`,
the series has only geometric decay and need not converge for arbitrary
`a`; moreover, every denominator used to define `psi` must be nonzero.  We
record the divergence explicitly.  The corrected convergence domain is
`m != 0` or `|a*q^n|<1`, and the second assertion is stated on the regular
orbit `a,a*q,...,a*q^(2*m)`.

The proof is exactly the elementary calculation in the book.  At the term
level, subtracting the `a*q` coefficient contributes `1-q^(j+1)`, which
cancels the last Euler factor in `(q;q)_(j+1)`.  Summation gives the first
assertion.  A finite induction then proves the telescoping product needed
for the second assertion.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_20

open RNotes
open scoped BigOperators

/-! ## The source series and its corrected convergence domain -/

/-- The standing Chapter 1 condition on the base `q`.  It makes every
finite Euler denominator nonzero. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The exact exponent `m*j^2+n*j` in Ramanujan's definition of `phi`. -/
def phiExponent (m n j : ℕ) : ℕ :=
  m * j ^ 2 + n * j

/-- The `j`th summand in the function `phi(a)` from Entry 1.7.20. -/
noncomputable def phiTerm (m n : ℕ) (a q : ℂ) (j : ℕ) : ℂ :=
  a ^ j * q ^ phiExponent m n j /
    RNotes.Upstream.finiteQPoch q q j

/-- The analytic value of Ramanujan's `phi(a)`, whenever its defining
series is summable.  The theorem interfaces below always expose a domain
that proves this summability. -/
noncomputable def phi (m n : ℕ) (a q : ℂ) : ℂ :=
  ∑' j : ℕ, phiTerm m n a q j

/-- The minimal elementary convergence split for `phi`.  Positive `m`
supplies quadratic decay for every `a`; when `m=0`, the effective geometric
ratio is `a*q^n` and must lie in the unit disk. -/
def PhiConvergent (m n : ℕ) (a q : ℂ) : Prop :=
  m ≠ 0 ∨ ‖a * q ^ n‖ < 1

/-- The corrected analytic domain combines the chapter hypothesis with the
missing convergence condition on `a` in the geometric case `m=0`. -/
def CorrectedDomain (m n : ℕ) (a q : ℂ) : Prop :=
  chapterDomain q ∧ PhiConvergent m n a q

/-- Multiplying `a` by a nonnegative power of `q` preserves the corrected
convergence condition.  This supplies every shifted `phi` occurring in the
two source assertions. -/
theorem phiConvergent_mul_q_pow (m n r : ℕ) (a q : ℂ)
    (hq : chapterDomain q) (h : PhiConvergent m n a q) :
    PhiConvergent m n (a * q ^ r) q := by
  rcases h with hm | hgeom
  · exact Or.inl hm
  · right
    have hpow : ‖q‖ ^ r ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    calc
      ‖(a * q ^ r) * q ^ n‖ = ‖a * q ^ n‖ * ‖q‖ ^ r := by
        rw [show (a * q ^ r) * q ^ n = (a * q ^ n) * q ^ r by ring,
          norm_mul, norm_pow]
      _ < 1 := mul_lt_one_of_nonneg_of_lt_one_left
        (norm_nonneg (a * q ^ n)) hgeom hpow

/-- If `m` is positive, its quadratic exponent dominates the forward
triangular number.  This is the quantitative reason that `phi` is entire in
`a` in the positive-`m` branch. -/
theorem triangular_le_phiExponent (m n j : ℕ) (hm : m ≠ 0) :
    RNotesQseries.triangular j ≤ phiExponent m n j := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hsq : RNotesQseries.triangular j ≤ j ^ 2 :=
    Entry_1_4_6.triangular_le_sq j
  have hmul : j ^ 2 ≤ m * j ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (j ^ 2) hm1]
  unfold phiExponent
  omega

/-- On the positive-`m` branch, the q-power in a summand is bounded by the
standard triangular q-tail used throughout Chapter 1. -/
theorem norm_phiPower_le_triangular (m n j : ℕ) (q : ℂ)
    (hq : chapterDomain q) (hm : m ≠ 0) :
    ‖q ^ phiExponent m n j‖ ≤
      ‖q ^ RNotesQseries.triangular j‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (triangular_le_phiExponent m n j hm)

/-- Ramanujan's defining series is absolutely summable on the corrected
domain.  The proof separates the genuinely quadratic and geometric cases,
using only a uniform bound for inverse Euler prefixes. -/
theorem phiTerm_summable (m n : ℕ) (a q : ℂ)
    (h : CorrectedDomain m n a q) : Summable (phiTerm m n a q) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q h.1
      (eulerPochhammerInfinity_ne_zero q h.1)
  by_cases hm : m = 0
  · subst m
    have hgeom : ‖a * q ^ n‖ < 1 := h.2.resolve_left (by simp)
    have hmajor : Summable (fun j : ℕ =>
        C * ‖a * q ^ n‖ ^ j) :=
      (summable_geometric_of_lt_one (norm_nonneg (a * q ^ n)) hgeom).mul_left C
    apply hmajor.of_norm_bounded
    intro j
    rw [phiTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    simp only [norm_pow]
    have hpower : ‖a‖ ^ j * ‖q‖ ^ phiExponent 0 n j =
        ‖a * q ^ n‖ ^ j := by
      simp only [phiExponent, zero_mul, zero_add, norm_mul, norm_pow,
        mul_pow, pow_mul]
    calc
      ‖a‖ ^ j * ‖q‖ ^ phiExponent 0 n j *
            ‖(RNotes.Upstream.finiteQPoch q q j)⁻¹‖ ≤
          ‖a * q ^ n‖ ^ j * C := by
        rw [hpower]
        gcongr
        exact hC j
      _ = C * ‖a * q ^ n‖ ^ j := by ring
  · have hmajor : Summable (fun j : ℕ =>
        C * (‖a‖ ^ j *
          ‖q ^ RNotesQseries.triangular j‖)) :=
      (EntirePochSeries.summable_pow_mul_triangular
        ‖a‖ q (norm_nonneg a) h.1).mul_left C
    apply hmajor.of_norm_bounded
    intro j
    rw [phiTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc
      ‖a‖ ^ j * ‖q ^ phiExponent m n j‖ *
            ‖(RNotes.Upstream.finiteQPoch q q j)⁻¹‖ ≤
          ‖a‖ ^ j *
            ‖q ^ RNotesQseries.triangular j‖ * C := by
        gcongr
        · exact norm_phiPower_le_triangular m n j q h.1 hm
        · exact hC j
      _ = C * (‖a‖ ^ j *
          ‖q ^ RNotesQseries.triangular j‖) := by ring

/-! ## The source's termwise cancellation and first assertion -/

/-- The exponent after shifting `j` by one separates into the source's
outside factor and the exponent of `phi(a*q^(2*m))`. -/
theorem phiExponent_succ (m n j : ℕ) :
    phiExponent m n (j + 1) =
      (m + n) + (2 * m) * j + phiExponent m n j := by
  unfold phiExponent
  ring

/-- The local identity behind formula (1.7.24).  Subtraction contributes
the factor `1-q^(j+1)` and the finite q-Pochhammer recurrence cancels it.
No infinite-series manipulation occurs in this step. -/
theorem phiTerm_succ_sub (m n j : ℕ) (a q : ℂ)
    (hq : chapterDomain q) :
    phiTerm m n a q (j + 1) - phiTerm m n (a * q) q (j + 1) =
      a * q ^ (m + n) * phiTerm m n (a * q ^ (2 * m)) q j := by
  have hden := finiteEulerPochhammer_ne_zero q hq j
  have hfactor : 1 - q * q ^ j ≠ 0 := by
    intro hz
    have hnorm : ‖q * q ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left
        (norm_nonneg q) hq (pow_le_one₀ (norm_nonneg q) hq.le)
    have : q * q ^ j = 1 := (sub_eq_zero.mp hz).symm
    rw [this] at hnorm
    norm_num at hnorm
  rw [phiTerm, phiTerm, phiTerm,
    RNotes.Upstream.finiteQPoch_succ, phiExponent_succ]
  field_simp [hden, hfactor]
  rw [mul_pow, pow_add, pow_add, pow_mul, pow_succ]
  ring

/-- The zeroth terms of `phi(a)` and `phi(a*q)` agree, so their difference
vanishes before the positive-index shift used in the source proof. -/
theorem phiTerm_zero_sub (m n : ℕ) (a q : ℂ) :
    phiTerm m n a q 0 - phiTerm m n (a * q) q 0 = 0 := by
  simp [phiTerm, phiExponent]

/-- Formula (1.7.24), stated with the corrected convergence domain. -/
noncomputable def firstStatement (m n : ℕ) (a q : ℂ) : Prop :=
  phi m n a q =
    phi m n (a * q) q +
      a * q ^ (m + n) * phi m n (a * q ^ (2 * m)) q

/-- Summing the local cancellation after separating its zero term proves
formula (1.7.24).  This theorem follows the three displayed lines of the
source proof without introducing a transformation theorem. -/
theorem firstAssertion (m n : ℕ) (a q : ℂ)
    (h : CorrectedDomain m n a q) : firstStatement m n a q := by
  have hshiftOne : CorrectedDomain m n (a * q) q :=
    ⟨h.1, by simpa [pow_one] using
      phiConvergent_mul_q_pow m n 1 a q h.1 h.2⟩
  have hshiftTwoM : CorrectedDomain m n (a * q ^ (2 * m)) q :=
    ⟨h.1, phiConvergent_mul_q_pow m n (2 * m) a q h.1 h.2⟩
  have ha := phiTerm_summable m n a q h
  have haq := phiTerm_summable m n (a * q) q hshiftOne
  have haqTwoM := phiTerm_summable m n (a * q ^ (2 * m)) q hshiftTwoM
  have hdiff := ha.sub haq
  rw [firstStatement, phi, phi, phi]
  calc
    (∑' j : ℕ, phiTerm m n a q j) =
        (∑' j : ℕ, phiTerm m n (a * q) q j) +
          ∑' j : ℕ,
            (phiTerm m n a q j - phiTerm m n (a * q) q j) := by
      rw [ha.tsum_sub haq]
      ring
    _ = (∑' j : ℕ, phiTerm m n (a * q) q j) +
          ∑' j : ℕ,
            (phiTerm m n a q (j + 1) -
              phiTerm m n (a * q) q (j + 1)) := by
      rw [hdiff.tsum_eq_zero_add, phiTerm_zero_sub, zero_add]
    _ = (∑' j : ℕ, phiTerm m n (a * q) q j) +
          ∑' j : ℕ, a * q ^ (m + n) *
            phiTerm m n (a * q ^ (2 * m)) q j := by
      congr 1
      exact tsum_congr fun j => phiTerm_succ_sub m n j a q h.1
    _ = (∑' j : ℕ, phiTerm m n (a * q) q j) +
          a * q ^ (m + n) *
            ∑' j : ℕ, phiTerm m n (a * q ^ (2 * m)) q j := by
      rw [tsum_mul_left]

/-! ## The omitted convergence qualification -/

/-- With both parameter and base equal to zero, every factor of the finite
q-Pochhammer product is one. -/
theorem finiteQPoch_zero_base (j : ℕ) :
    RNotes.Upstream.finiteQPoch (0 : ℂ) 0 j = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, ih]
      simp

/-- At `m=n=0`, `q=0`, and `a=2`, every Euler denominator is one and the
source summand is simply `2^j`. -/
theorem divergentExample_phiTerm (j : ℕ) :
    phiTerm 0 0 2 0 j = (2 : ℂ) ^ j := by
  rw [phiTerm, finiteQPoch_zero_base]
  simp [phiExponent]

/-- The chapter condition and the printed nonnegativity of `m,n` do not
ensure convergence.  The term test at the explicit geometric example proves
that the first displayed `phi` need not have an analytic value. -/
theorem printedDomain_allows_divergent_phi :
    chapterDomain 0 ∧ ¬ Summable (phiTerm 0 0 2 0) := by
  constructor
  · norm_num [chapterDomain]
  · intro hs
    have ht : Filter.Tendsto (fun j : ℕ => ‖phiTerm 0 0 2 0 j‖)
        Filter.atTop (nhds 0) := by
      simpa using hs.tendsto_atTop_zero.norm
    have hbound : ∀ᶠ j : ℕ in Filter.atTop,
        (1 : ℝ) ≤ ‖phiTerm 0 0 2 0 j‖ :=
      Filter.Eventually.of_forall fun j => by
        rw [divergentExample_phiTerm, norm_pow]
        norm_num
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hone : Filter.Tendsto (fun _j : ℕ => (1 : ℝ))
        Filter.atTop (nhds 1) := tendsto_const_nhds
    have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hone ht hbound
    norm_num at this

/-- The corrected domain supplies the convergence of all three series and
the exact identity printed as (1.7.24).  This theorem records the semantic
bridge from the source's informal sums to their Lean `tsum` values. -/
theorem firstRelationToSource (m n : ℕ) (a q : ℂ)
    (h : CorrectedDomain m n a q) :
    Summable (phiTerm m n a q) ∧
      Summable (phiTerm m n (a * q) q) ∧
      Summable (phiTerm m n (a * q ^ (2 * m)) q) ∧
      firstStatement m n a q := by
  have hOne : CorrectedDomain m n (a * q) q :=
    ⟨h.1, by simpa [pow_one] using
      phiConvergent_mul_q_pow m n 1 a q h.1 h.2⟩
  have hTwo : CorrectedDomain m n (a * q ^ (2 * m)) q :=
    ⟨h.1, phiConvergent_mul_q_pow m n (2 * m) a q h.1 h.2⟩
  exact ⟨phiTerm_summable m n a q h,
    phiTerm_summable m n (a * q) q hOne,
    phiTerm_summable m n (a * q ^ (2 * m)) q hTwo,
    firstAssertion m n a q h⟩

/-! ## The quotient function and finite telescoping product -/

/-- Ramanujan's quotient `psi(a)=phi(a*q)/phi(a)`.  Public theorems use it
only on a locus where the denominator is explicitly nonzero. -/
noncomputable def psi (m n : ℕ) (a q : ℂ) : ℂ :=
  phi m n (a * q) q / phi m n a q

/-- The product of the first `k` consecutive quotient values,
`psi(a) psi(a*q) ... psi(a*q^(k-1))`. -/
noncomputable def psiProduct (m n : ℕ) (a q : ℂ) (k : ℕ) : ℂ :=
  ∏ r ∈ Finset.range k, psi m n (a * q ^ r) q

/-- The regular locus required by the second assertion.  Convergence at
`a` propagates to all shifted arguments, while nonvanishing is required at
the `2*m+1` endpoints used by the telescoping quotient. -/
def RegularOrbit (m n : ℕ) (a q : ℂ) : Prop :=
  CorrectedDomain m n a q ∧
    ∀ r : ℕ, r ≤ 2 * m → phi m n (a * q ^ r) q ≠ 0

/-- The second assertion exactly as printed, with the finite string of
`2*m` quotient factors represented by `psiProduct`. -/
noncomputable def secondStatement (m n : ℕ) (a q : ℂ) : Prop :=
  1 = psi m n a q +
    a * q ^ (m + n) * psiProduct m n a q (2 * m)

/-- A single quotient at the shifted argument `a*q^r` has numerator
`phi(a*q^(r+1))`.  This small normalization keeps the telescoping proof
independent of syntactic power associations. -/
theorem psi_shift (m n r : ℕ) (a q : ℂ) :
    psi m n (a * q ^ r) q =
      phi m n (a * q ^ (r + 1)) q /
        phi m n (a * q ^ r) q := by
  unfold psi
  rw [show (a * q ^ r) * q = a * q ^ (r + 1) by
    rw [pow_succ]
    ring]

/-- The finite product of consecutive `psi` values telescopes to the ratio
of its endpoint `phi` values.  This is the exact finite argument invoked in
the last paragraph of the source proof. -/
theorem psiProduct_eq_phi_ratio (m n k : ℕ) (a q : ℂ)
    (hnz : ∀ r : ℕ, r ≤ k → phi m n (a * q ^ r) q ≠ 0) :
    psiProduct m n a q k =
      phi m n (a * q ^ k) q / phi m n a q := by
  induction k with
  | zero =>
      have hzero := hnz 0 (by omega)
      have hzero' : phi m n a q ≠ 0 := by simpa using hzero
      simp [psiProduct, hzero']
  | succ k ih =>
      have hprefix : ∀ r : ℕ, r ≤ k →
          phi m n (a * q ^ r) q ≠ 0 :=
        fun r hr => hnz r (by omega)
      have hk := hnz k (by omega)
      have hzero := hnz 0 (by omega)
      rw [psiProduct, Finset.prod_range_succ]
      change psiProduct m n a q k * psi m n (a * q ^ k) q = _
      rw [ih hprefix, psi_shift]
      field_simp [hk, hzero]

/-- Dividing formula (1.7.24) by `phi(a)` and replacing its endpoint ratio
by the finite telescoping product proves Ramanujan's second assertion. -/
theorem secondAssertion (m n : ℕ) (a q : ℂ)
    (h : RegularOrbit m n a q) : secondStatement m n a q := by
  have hfirst := firstAssertion m n a q h.1
  have hproduct := psiProduct_eq_phi_ratio m n (2 * m) a q h.2
  have hzero : phi m n a q ≠ 0 := by
    simpa using h.2 0 (by omega)
  rw [secondStatement, hproduct, psi]
  rw [firstStatement] at hfirst
  field_simp [hzero]
  exact hfirst

/-! ## Source status of the second assertion -/

/-- The same permitted geometric example already makes `phi` divergent,
so the printed definition of `psi` and hence the second assertion are not
analytic on the unrestricted source domain.  Even after convergence is
repaired, `RegularOrbit` records the separately omitted nonzero denominators. -/
theorem printedDomain_does_not_define_psi :
    chapterDomain 0 ∧ ¬ Summable (phiTerm 0 0 2 0) :=
  printedDomain_allows_divergent_phi

/-- On the corrected regular orbit, every source series is convergent, the
finite quotient product equals the endpoint ratio, and the second displayed
identity holds.  This makes explicit all analytic premises hidden by the
book's phrase "upon dividing". -/
theorem secondRelationToSource (m n : ℕ) (a q : ℂ)
    (h : RegularOrbit m n a q) :
    (∀ r : ℕ, r ≤ 2 * m →
      Summable (phiTerm m n (a * q ^ r) q)) ∧
      psiProduct m n a q (2 * m) =
        phi m n (a * q ^ (2 * m)) q / phi m n a q ∧
      secondStatement m n a q := by
  refine ⟨?_, psiProduct_eq_phi_ratio m n (2 * m) a q h.2,
    secondAssertion m n a q h⟩
  intro r _hr
  exact phiTerm_summable m n (a * q ^ r) q
    ⟨h.1.1, phiConvergent_mul_q_pow m n r a q h.1.1 h.1.2⟩

end RNotes.PartII.Chapter01.Entry_1_7_20


