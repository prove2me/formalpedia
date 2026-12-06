-- Prove2me | Definitions.hex_0b.hex_4e.Def_RNotes_PartI_Chapter16_Entry_16_1_4_Proof
-- name    : RNotes_PartI_Chapter16_Entry_16_1_4_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:20.042048+00:00
-- url     : https://prove2.me/theorems/0b4e9fca-8dee-50f2-b262-9f45a442d101
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_4_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_4_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 39 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_4_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_e8.hex_bf.Def_RNotes_PartI_Chapter16_Entry_16_1_4
import Definitions.hex_7f.hex_57.Def_RNotes_PartI_Chapter16_Entry_16_1_3_Proof
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.4 -- corrected analytic proof

The printed hypotheses are insufficient for the analytic q-product identity:
at least the zero-nome-boundary k = 0 must be excluded, and the absolute
double-series proof uses the two shifted parameters

  A = a * exp(-k^2 + 2mk),
  B = b * exp(-k^2 - 2mk)

inside the open unit disk.

The public source-facing literalStatement is left untouched.  The final
theorem below adds these analytic hypotheses at the proof-theorem level.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_4_Proof

open RNotes.PartI.Chapter16.Entry_16_1_4
open RNotes.PartI.Chapter16.Entry_16_1_3_Proof
open RNotes
open RNotes.PartII.Chapter01
open scoped BigOperators
open MeasureTheory

/-! ## Nome and shifted post-Gaussian parameters -/

noncomputable def nome (k : ℝ) : ℂ :=
  Complex.exp (-2 * (k : ℂ) ^ 2)

noncomputable def shiftedA (a : ℂ) (m k : ℝ) : ℂ :=
  a * Complex.exp (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k)

noncomputable def shiftedB (b : ℂ) (m k : ℝ) : ℂ :=
  b * Complex.exp (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k)

/-- The exact analytic domain used by the double-series proof. -/
def AnalyticDomain (a b : ℂ) (m k : ℝ) : Prop :=
  k ≠ 0 ∧
    ‖shiftedA a m k‖ < 1 ∧
    ‖shiftedB b m k‖ < 1

/-- Real Gaussian shift belonging to the pair (n,l). -/
def gaussianShift (m k : ℝ) (p : ℕ × ℕ) : ℝ :=
  m + (p.1 : ℝ) * k - (p.2 : ℝ) * k

/-! ## Source integrand and target -/

noncomputable def sourceIntegrand
    (a b : ℂ) (m k : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
    qPochhammerInfinity
      (-a * Complex.exp (-2 * (k : ℂ) ^ 2 + 2 * k * x))
      (Complex.exp (-2 * (k : ℂ) ^ 2)) *
    qPochhammerInfinity
      (-b * Complex.exp (-2 * (k : ℂ) ^ 2 - 2 * k * x))
      (Complex.exp (-2 * (k : ℂ) ^ 2))

noncomputable def targetValue (a b : ℂ) (m k : ℝ) : ℂ :=
  Real.sqrt Real.pi * Complex.exp (m ^ 2) *
      qPochhammerInfinity
        (a * b * Complex.exp (-2 * (k : ℂ) ^ 2))
        (Complex.exp (-2 * (k : ℂ) ^ 2)) /
    (qPochhammerInfinity
        (a * Complex.exp (-(k : ℂ) ^ 2 + 2 * m * k))
        (Complex.exp (-2 * (k : ℂ) ^ 2)) *
      qPochhammerInfinity
        (b * Complex.exp (-(k : ℂ) ^ 2 - 2 * m * k))
        (Complex.exp (-2 * (k : ℂ) ^ 2)))

/-! ## The two double-series normalizations -/

/--
Coefficient before Gaussian integration, directly from the two Euler
expansions.
-/
noncomputable def preCoeff
    (a b : ℂ) (k : ℝ) (p : ℕ × ℕ) : ℂ :=
  a ^ p.1 * b ^ p.2 *
      nome k ^
        (RNotesQseries.triangular p.1 +
          RNotesQseries.triangular p.2) /
    (Upstream.finiteQPoch (nome k) (nome k) p.1 *
      Upstream.finiteQPoch (nome k) (nome k) p.2)

/-- One term of the expanded integrand. -/
noncomputable def rawTerm
    (a b : ℂ) (m k : ℝ) (p : ℕ × ℕ) (x : ℝ) : ℂ :=
  preCoeff a b k p *
    Complex.exp
      (-(x : ℂ) ^ 2 +
        2 * (gaussianShift m k p : ℂ) * x)

/--
Post-Gaussian coefficient, normalized for the final q-binomial summation.
-/
noncomputable def doubleTerm
    (A B Q : ℂ) (p : ℕ × ℕ) : ℂ :=
  qBinomialTerm 0 Q A p.1 *
    qBinomialTerm 0 Q B p.2 *
    Q ^ (p.1 * p.2)

/-! ## Elementary algebra -/

private theorem nome_norm_lt_one (k : ℝ) (hk : k ≠ 0) :
    ‖nome k‖ < 1 := by
  have hk2 : 0 < k ^ 2 := by positivity
  unfold nome
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hcast :
      (-2 * (k : ℂ) ^ 2) = ((-2 * k ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  linarith

private theorem nome_pow (k : ℝ) (N : ℕ) :
    nome k ^ N =
      Complex.exp ((N : ℂ) * (-2 * (k : ℂ) ^ 2)) := by
  unfold nome
  rw [← Complex.exp_nat_mul]

private theorem exp_pow_nat (z : ℂ) (N : ℕ) :
    Complex.exp z ^ N = Complex.exp ((N : ℂ) * z) := by
  rw [← Complex.exp_nat_mul]

private theorem two_triangular_cast (n : ℕ) :
    (2 : ℂ) * (RNotesQseries.triangular n : ℂ) =
      (n : ℂ) * ((n : ℂ) + 1) := by
  exact_mod_cast RNotesQseries.two_mul_triangular n

private theorem qBinomialTerm_zero
    (Q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 Q z n =
      z ^ n / Upstream.finiteQPoch Q Q n := by
  unfold qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

private theorem qBinomialTerm_finite_mul_zero
    (B Q A : ℂ) (n : ℕ) :
    qBinomialTerm B Q A n =
      Upstream.finiteQPoch B Q n *
        qBinomialTerm 0 Q A n := by
  unfold qBinomialTerm qBinomialCoefficient
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

private theorem shiftedA_mul_shiftedB
    (a b : ℂ) (m k : ℝ) :
    shiftedA a m k * shiftedB b m k =
      a * b * nome k := by
  unfold shiftedA shiftedB nome
  have hexp :
      Complex.exp (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) *
          Complex.exp (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k) =
        Complex.exp (-2 * (k : ℂ) ^ 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    a * Complex.exp (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) *
          (b * Complex.exp (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k)) =
        a * b *
          (Complex.exp (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) *
            Complex.exp (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k)) := by
      ring
    _ = a * b * Complex.exp (-2 * (k : ℂ) ^ 2) := by
      rw [hexp]

private theorem positiveEulerParameter
    (a : ℂ) (k x : ℝ) :
    -(a * Complex.exp (2 * k * x)) * nome k =
      -a * Complex.exp
        (-2 * (k : ℂ) ^ 2 + 2 * k * x) := by
  unfold nome
  have hexp :
      Complex.exp (2 * k * x) *
          Complex.exp (-2 * (k : ℂ) ^ 2) =
        Complex.exp
          (-2 * (k : ℂ) ^ 2 + 2 * k * x) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    -(a * Complex.exp (2 * k * x)) *
          Complex.exp (-2 * (k : ℂ) ^ 2) =
        -a *
          (Complex.exp (2 * k * x) *
            Complex.exp (-2 * (k : ℂ) ^ 2)) := by
      ring
    _ = -a * Complex.exp
          (-2 * (k : ℂ) ^ 2 + 2 * k * x) := by
      rw [hexp]

private theorem negativeEulerParameter
    (b : ℂ) (k x : ℝ) :
    -(b * Complex.exp (-2 * k * x)) * nome k =
      -b * Complex.exp
        (-2 * (k : ℂ) ^ 2 - 2 * k * x) := by
  unfold nome
  have hexp :
      Complex.exp (-2 * k * x) *
          Complex.exp (-2 * (k : ℂ) ^ 2) =
        Complex.exp
          (-2 * (k : ℂ) ^ 2 - 2 * k * x) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    -(b * Complex.exp (-2 * k * x)) *
          Complex.exp (-2 * (k : ℂ) ^ 2) =
        -b *
          (Complex.exp (-2 * k * x) *
            Complex.exp (-2 * (k : ℂ) ^ 2)) := by
      ring
    _ = -b * Complex.exp
          (-2 * (k : ℂ) ^ 2 - 2 * k * x) := by
      rw [hexp]

/-! ## Pointwise expansion of both q-products -/

private theorem expandedPair_eq_raw
    (a b : ℂ) (m k : ℝ) (n l : ℕ) (x : ℝ) :
    Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
        Entry_1_4_6.eulerParameterTerm
          (nome k)
          (a * Complex.exp (2 * k * x)) n *
        Entry_1_4_6.eulerParameterTerm
          (nome k)
          (b * Complex.exp (-2 * k * x)) l =
      rawTerm a b m k (n, l) x := by
  have hca :
      (a * Complex.exp (2 * k * x)) ^ n =
        a ^ n * Complex.exp
          (2 * (k : ℂ) * (n : ℂ) * x) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hcb :
      (b * Complex.exp (-2 * k * x)) ^ l =
        b ^ l * Complex.exp
          (-2 * (k : ℂ) * (l : ℂ) * x) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hexp :
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
          Complex.exp (2 * (k : ℂ) * (n : ℂ) * x) *
          Complex.exp (-2 * (k : ℂ) * (l : ℂ) * x) =
        Complex.exp
          (-(x : ℂ) ^ 2 +
            2 * (gaussianShift m k (n, l) : ℂ) * x) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp [gaussianShift]
    push_cast
    ring
  have hpow :
      nome k ^ RNotesQseries.triangular n *
          nome k ^ RNotesQseries.triangular l =
        nome k ^
          (RNotesQseries.triangular n +
            RNotesQseries.triangular l) := by
    rw [pow_add]
  unfold Entry_1_4_6.eulerParameterTerm rawTerm preCoeff
  dsimp only
  rw [hca, hcb]
  calc
    Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
          (a ^ n *
              Complex.exp (2 * (k : ℂ) * (n : ℂ) * x) *
              nome k ^ RNotesQseries.triangular n /
            Upstream.finiteQPoch (nome k) (nome k) n) *
          (b ^ l *
              Complex.exp (-2 * (k : ℂ) * (l : ℂ) * x) *
              nome k ^ RNotesQseries.triangular l /
            Upstream.finiteQPoch (nome k) (nome k) l) =
        (a ^ n * b ^ l *
            (nome k ^ RNotesQseries.triangular n *
              nome k ^ RNotesQseries.triangular l) /
          (Upstream.finiteQPoch (nome k) (nome k) n *
            Upstream.finiteQPoch (nome k) (nome k) l)) *
          (Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
            Complex.exp (2 * (k : ℂ) * (n : ℂ) * x) *
            Complex.exp (-2 * (k : ℂ) * (l : ℂ) * x)) := by
      ring
    _ =
        (a ^ n * b ^ l *
            nome k ^
              (RNotesQseries.triangular n +
                RNotesQseries.triangular l) /
          (Upstream.finiteQPoch (nome k) (nome k) n *
            Upstream.finiteQPoch (nome k) (nome k) l)) *
          Complex.exp
            (-(x : ℂ) ^ 2 +
              2 * (gaussianShift m k (n, l) : ℂ) * x) := by
      rw [hpow, hexp]

private theorem sourceIntegrand_eq_tsum_raw
    (a b : ℂ) (m k : ℝ)
    (hQ : ‖nome k‖ < 1) (x : ℝ) :
    sourceIntegrand a b m k x =
      ∑' p : ℕ × ℕ, rawTerm a b m k p x := by
  have hEa :=
    Entry_1_4_6.eulerParameterSeries_eq_product
      (nome k)
      (a * Complex.exp (2 * k * x)) hQ
  rw [positiveEulerParameter a k x] at hEa
  have hEb :=
    Entry_1_4_6.eulerParameterSeries_eq_product
      (nome k)
      (b * Complex.exp (-2 * k * x)) hQ
  rw [negativeEulerParameter b k x] at hEb

  have hsa :=
    Entry_1_4_8.eulerParameterSeries_summable
      (nome k)
      (a * Complex.exp (2 * k * x)) hQ
  have hsb :=
    Entry_1_4_8.eulerParameterSeries_summable
      (nome k)
      (b * Complex.exp (-2 * k * x)) hQ

  have hprod :
      Entry_1_4_6.eulerParameterSeries
          (nome k)
          (a * Complex.exp (2 * k * x)) *
        Entry_1_4_6.eulerParameterSeries
          (nome k)
          (b * Complex.exp (-2 * k * x)) =
        ∑' p : ℕ × ℕ,
          Entry_1_4_6.eulerParameterTerm
              (nome k)
              (a * Complex.exp (2 * k * x)) p.1 *
            Entry_1_4_6.eulerParameterTerm
              (nome k)
              (b * Complex.exp (-2 * k * x)) p.2 := by
    simpa [Entry_1_4_6.eulerParameterSeries] using
      (tsum_mul_tsum_of_summable_norm hsa.norm hsb.norm)

  calc
    sourceIntegrand a b m k x =
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
          Entry_1_4_6.eulerParameterSeries
            (nome k)
            (a * Complex.exp (2 * k * x)) *
          Entry_1_4_6.eulerParameterSeries
            (nome k)
            (b * Complex.exp (-2 * k * x)) := by
      unfold sourceIntegrand
      simp [nome] at hEa hEb ⊢
      rw [← hEa, ← hEb]
    _ =
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
          (Entry_1_4_6.eulerParameterSeries
              (nome k)
              (a * Complex.exp (2 * k * x)) *
            Entry_1_4_6.eulerParameterSeries
              (nome k)
              (b * Complex.exp (-2 * k * x))) := by
      ring
    _ =
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
          (∑' p : ℕ × ℕ,
            Entry_1_4_6.eulerParameterTerm
                (nome k)
                (a * Complex.exp (2 * k * x)) p.1 *
              Entry_1_4_6.eulerParameterTerm
                (nome k)
                (b * Complex.exp (-2 * k * x)) p.2) := by
      rw [hprod]
    _ =
        ∑' p : ℕ × ℕ,
          Complex.exp (-(x : ℂ) ^ 2 + 2 * (m : ℂ) * x) *
            (Entry_1_4_6.eulerParameterTerm
                (nome k)
                (a * Complex.exp (2 * k * x)) p.1 *
              Entry_1_4_6.eulerParameterTerm
                (nome k)
                (b * Complex.exp (-2 * k * x)) p.2) := by
      rw [← tsum_mul_left]
    _ = ∑' p : ℕ × ℕ, rawTerm a b m k p x := by
      apply tsum_congr
      intro p
      cases p with
      | mk n l =>
        rw [← expandedPair_eq_raw a b m k n l x]
        ring

/-! ## Gaussian integral package -/

private theorem gaussian_integrable (s : ℝ) :
    Integrable
      (fun x : ℝ =>
        Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)) := by
  have h : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)) =
      (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (s : ℂ) * x + 0)) := by
    funext x
    ring_nf
  rw [h]
  apply integrable_cexp_quadratic (by norm_num) (2 * (s : ℂ)) 0

private theorem gaussian_integral (s : ℝ) :
    (∫ x : ℝ,
      Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x) ∂volume) =
      Real.sqrt Real.pi * Complex.exp (s ^ 2) := by
  have h : (fun x : ℝ => Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)) =
      (fun x : ℝ => Complex.exp ((-1 : ℂ) * x ^ 2 + 2 * (s : ℂ) * x + 0)) := by
    funext x
    ring_nf
  rw [h]
  rw [integral_cexp_quadratic (by norm_num) (2 * (s : ℂ)) 0]
  -- Simplify: (π/1)^(1/2) = √π and -c^2/(-4) = c^2/4 = s^2
  have h₁ : (Real.pi / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = Real.sqrt Real.pi := by
    have h₁₁ : (Real.pi / -(-1 : ℂ)) = (Real.pi : ℂ) := by norm_num
    rw [h₁₁]
    have h₁₂ : ((Real.pi ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by linarith [Real.pi_pos]) (1 / 2 : ℝ)]
    have h₁₃ : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h₁₃]
    rw [← h₁₂]
    norm_cast
    rw [Real.sqrt_eq_rpow]
  rw [h₁]
  have h₂ : (0 : ℂ) - (2 * (s : ℂ)) ^ 2 / (4 * (-1 : ℂ)) = (s ^ 2 : ℂ) := by
    ring_nf
  rw [h₂]
private theorem gaussian_norm_integral (s : ℝ) :
    (∫ x : ℝ,
      ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)‖ ∂volume) =
      Real.sqrt Real.pi * Real.exp (s ^ 2) := by
  -- ‖exp(z)‖ = exp(Re(z)), and Re(-x^2 + 2*s*x) = -x^2 + 2*s*x since s is real
  have h₁ : ∀ x : ℝ, ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)‖ =
      Real.exp (-(x : ℝ) ^ 2 + 2 * s * x) := by
    intro x
    rw [Complex.norm_exp]
    have h₂ : Complex.re (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x) = -(x : ℝ) ^ 2 + 2 * s * x := by
      simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, pow_two]
      <;> ring_nf <;> norm_num
    rw [h₂]
  have h₂ : (fun x : ℝ => ‖Complex.exp (-(x : ℂ) ^ 2 + 2 * (s : ℂ) * x)‖) =
      (fun x : ℝ => Real.exp (-(x : ℝ) ^ 2 + 2 * s * x)) := by
    funext x
    rw [h₁ x]
  rw [h₂]
  -- Complete the square: -x^2 + 2*s*x = -(x-s)^2 + s^2
  have h₃ : (fun x : ℝ => Real.exp (-(x : ℝ) ^ 2 + 2 * s * x)) =
      (fun x : ℝ => Real.exp (s ^ 2) * Real.exp (-(x - s) ^ 2)) := by
    funext x
    have h₄ : -(x : ℝ) ^ 2 + 2 * s * x = -(x - s) ^ 2 + s ^ 2 := by ring
    rw [h₄]
    rw [Real.exp_add]
    ring_nf
  rw [h₃]
  rw [integral_const_mul]
  -- Translation invariance: ∫ exp(-(x-s)²) dx = √π
  have h₄ : ∫ x : ℝ, Real.exp (-(x - s) ^ 2) ∂volume = Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-y ^ 2)) s]
    have h_rewrite : (fun y : ℝ => Real.exp (-y ^ 2)) = (fun y : ℝ => Real.exp (-1 * y ^ 2)) := by
      funext y
      ring_nf
    rw [h_rewrite]
    rw [integral_gaussian (1 : ℝ)]
    simp [Real.sqrt_div, Real.sqrt_one]
  rw [h₄]
  simpa [mul_comm]

/-! ## Algebra after Gaussian integration -/

private theorem integratedWeight
    (m k : ℝ) (n l : ℕ) :
    nome k ^
          (RNotesQseries.triangular n +
            RNotesQseries.triangular l) *
        Complex.exp ((gaussianShift m k (n, l) : ℂ) ^ 2) =
      Complex.exp ((m : ℂ) ^ 2) *
        Complex.exp
            (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) ^ n *
        Complex.exp
            (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k) ^ l *
        nome k ^ (n * l) := by
  simp only [nome_pow, exp_pow_nat]
  simp only [← Complex.exp_add]
  congr 1
  have hn := two_triangular_cast n
  have hl := two_triangular_cast l
  simp [gaussianShift]
  push_cast
  linear_combination
    -(k : ℂ) ^ 2 * hn - (k : ℂ) ^ 2 * hl

private theorem integratedBalance
    (a b : ℂ) (m k : ℝ) (n l : ℕ) :
    preCoeff a b k (n, l) *
        Complex.exp ((gaussianShift m k (n, l) : ℂ) ^ 2) =
      Complex.exp ((m : ℂ) ^ 2) *
        doubleTerm
          (shiftedA a m k) (shiftedB b m k) (nome k)
          (n, l) := by
  have hA :
      shiftedA a m k ^ n =
        a ^ n *
          Complex.exp
            (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) ^ n := by
    unfold shiftedA
    rw [mul_pow]
  have hB :
      shiftedB b m k ^ l =
        b ^ l *
          Complex.exp
            (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k) ^ l := by
    unfold shiftedB
    rw [mul_pow]
  have hw := integratedWeight m k n l
  unfold doubleTerm
  rw [qBinomialTerm_zero, qBinomialTerm_zero, hA, hB]
  calc
    preCoeff a b k (n, l) *
          Complex.exp ((gaussianShift m k (n, l) : ℂ) ^ 2) =
        (a ^ n * b ^ l /
          (Upstream.finiteQPoch (nome k) (nome k) n *
            Upstream.finiteQPoch (nome k) (nome k) l)) *
          (nome k ^
              (RNotesQseries.triangular n +
                RNotesQseries.triangular l) *
            Complex.exp
              ((gaussianShift m k (n, l) : ℂ) ^ 2)) := by
      unfold preCoeff
      ring
    _ =
        (a ^ n * b ^ l /
          (Upstream.finiteQPoch (nome k) (nome k) n *
            Upstream.finiteQPoch (nome k) (nome k) l)) *
          (Complex.exp ((m : ℂ) ^ 2) *
            Complex.exp
                (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) ^ n *
            Complex.exp
                (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k) ^ l *
            nome k ^ (n * l)) := by
      rw [hw]
    _ =
        Complex.exp ((m : ℂ) ^ 2) *
          ((a ^ n *
              Complex.exp
                (-(k : ℂ) ^ 2 + 2 * (m : ℂ) * k) ^ n /
            Upstream.finiteQPoch (nome k) (nome k) n) *
          (b ^ l *
              Complex.exp
                (-(k : ℂ) ^ 2 - 2 * (m : ℂ) * k) ^ l /
            Upstream.finiteQPoch (nome k) (nome k) l) *
          nome k ^ (n * l)) := by
      ring

/-! ## Termwise integrability and L1 norm -/

private theorem rawTerm_integrable
    (a b : ℂ) (m k : ℝ) (p : ℕ × ℕ) :
    Integrable (rawTerm a b m k p) := by
  have hg := gaussian_integrable (gaussianShift m k p)
  first | exact hg.const_mul (preCoeff a b k p)
        | (have hsimpa_aux := hg.const_mul (preCoeff a b k p); simp [rawTerm, Integrable] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hg.const_mul (preCoeff a b k p); simp [rawTerm, Integrable] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta rawTerm; simpa [rawTerm, Integrable] using hg.const_mul (preCoeff a b k p))
        | (delta Integrable; simpa [rawTerm, Integrable] using hg.const_mul (preCoeff a b k p))
        | simpa [rawTerm, Integrable] using hg.const_mul (preCoeff a b k p)

private theorem rawTerm_integral
    (a b : ℂ) (m k : ℝ) (p : ℕ × ℕ) :
    (∫ x : ℝ, rawTerm a b m k p x ∂volume) =
      Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        doubleTerm
          (shiftedA a m k) (shiftedB b m k) (nome k) p := by
  rcases p with ⟨n, l⟩
  have hg := gaussian_integral (gaussianShift m k (n, l))
  calc
    (∫ x : ℝ, rawTerm a b m k (n, l) x ∂volume) =
        preCoeff a b k (n, l) *
          (∫ x : ℝ,
            Complex.exp
              (-(x : ℂ) ^ 2 +
                2 * (gaussianShift m k (n, l) : ℂ) * x)
            ∂volume) := by
      unfold rawTerm
      rw [integral_const_mul]
    _ =
        preCoeff a b k (n, l) *
          (Real.sqrt Real.pi *
            Complex.exp ((gaussianShift m k (n, l)) ^ 2)) := by
      rw [hg]
    _ =
        Real.sqrt Real.pi *
          (preCoeff a b k (n, l) *
            Complex.exp
              ((gaussianShift m k (n, l) : ℂ) ^ 2)) := by
      ring
    _ =
        Real.sqrt Real.pi *
          (Complex.exp ((m : ℂ) ^ 2) *
            doubleTerm
              (shiftedA a m k) (shiftedB b m k) (nome k)
              (n, l)) := by
      rw [integratedBalance]
    _ =
        Real.sqrt Real.pi * Complex.exp (m ^ 2) *
          doubleTerm
            (shiftedA a m k) (shiftedB b m k) (nome k)
            (n, l) := by
      ring

private theorem rawTerm_integral_norm
    (a b : ℂ) (m k : ℝ) (p : ℕ × ℕ) :
    (∫ x : ℝ, ‖rawTerm a b m k p x‖ ∂volume) =
      Real.sqrt Real.pi * Real.exp (m ^ 2) *
        ‖doubleTerm
          (shiftedA a m k) (shiftedB b m k) (nome k) p‖ := by
  rcases p with ⟨n, l⟩
  have hg := gaussian_norm_integral (gaussianShift m k (n, l))
  have hbal :=
    congrArg norm (integratedBalance a b m k n l)
  have hbal' :
      ‖preCoeff a b k (n, l)‖ *
          Real.exp ((gaussianShift m k (n, l)) ^ 2) =
        Real.exp (m ^ 2) *
          ‖doubleTerm
            (shiftedA a m k) (shiftedB b m k) (nome k)
            (n, l)‖ := by
    simpa [norm_mul, Complex.norm_exp, pow_two, Complex.mul_re] using hbal
  calc
    (∫ x : ℝ, ‖rawTerm a b m k (n, l) x‖ ∂volume) =
        ∫ x : ℝ,
          ‖preCoeff a b k (n, l)‖ *
            ‖Complex.exp
              (-(x : ℂ) ^ 2 +
                2 * (gaussianShift m k (n, l) : ℂ) * x)‖
          ∂volume := by
      congr
      ext x
      rw [rawTerm, norm_mul]
    _ =
        ‖preCoeff a b k (n, l)‖ *
          (∫ x : ℝ,
            ‖Complex.exp
              (-(x : ℂ) ^ 2 +
                2 * (gaussianShift m k (n, l) : ℂ) * x)‖
            ∂volume) := by
      rw [integral_const_mul]
    _ =
        ‖preCoeff a b k (n, l)‖ *
          (Real.sqrt Real.pi *
            Real.exp ((gaussianShift m k (n, l)) ^ 2)) := by
      rw [hg]
    _ =
        Real.sqrt Real.pi *
          (‖preCoeff a b k (n, l)‖ *
            Real.exp ((gaussianShift m k (n, l)) ^ 2)) := by
      ring
    _ =
        Real.sqrt Real.pi *
          (Real.exp (m ^ 2) *
            ‖doubleTerm
              (shiftedA a m k) (shiftedB b m k) (nome k)
              (n, l)‖) := by
      rw [hbal']
    _ =
        Real.sqrt Real.pi * Real.exp (m ^ 2) *
          ‖doubleTerm
            (shiftedA a m k) (shiftedB b m k) (nome k)
            (n, l)‖ := by
      ring

/-! ## Absolute convergence of the normalized double series -/

private theorem doubleTerm_norm_summable
    (A B Q : ℂ)
    (hQ : ‖Q‖ < 1) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖doubleTerm A B Q p‖) := by
  have hAn :=
    qBinomialSeries_norm_summable 0 Q A hQ hA
  have hBn :=
    qBinomialSeries_norm_summable 0 Q B hQ hB
  have hmajor :
      Summable
        (fun p : ℕ × ℕ =>
          ‖qBinomialTerm 0 Q A p.1 *
            qBinomialTerm 0 Q B p.2‖) :=
    hAn.mul_norm hBn
  apply Summable.of_nonneg_of_le
    (fun p => norm_nonneg (doubleTerm A B Q p)) _ hmajor
  rintro ⟨n, l⟩
  have hQpow : ‖Q‖ ^ (n * l) ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    ‖doubleTerm A B Q (n, l)‖ =
        ‖qBinomialTerm 0 Q A n *
          qBinomialTerm 0 Q B l *
          Q ^ (n * l)‖ := rfl
    _ ≤
        ‖qBinomialTerm 0 Q A n *
          qBinomialTerm 0 Q B l‖ *
          ‖Q ^ (n * l)‖ :=
      norm_mul_le _ _
    _ =
        ‖qBinomialTerm 0 Q A n *
          qBinomialTerm 0 Q B l‖ *
          ‖Q‖ ^ (n * l) := by
      rw [norm_pow]
    _ ≤
        ‖qBinomialTerm 0 Q A n *
          qBinomialTerm 0 Q B l‖ * 1 := by
      exact mul_le_mul_of_nonneg_left hQpow (norm_nonneg _)
    _ =
        ‖qBinomialTerm 0 Q A n *
          qBinomialTerm 0 Q B l‖ := by
      ring

private theorem doubleTerm_summable
    (A B Q : ℂ)
    (hQ : ‖Q‖ < 1) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    Summable (doubleTerm A B Q) :=
  (doubleTerm_norm_summable A B Q hQ hA hB).of_norm

private theorem rawL1_summable
    (a b : ℂ) (m k : ℝ)
    (hQ : ‖nome k‖ < 1)
    (hA : ‖shiftedA a m k‖ < 1)
    (hB : ‖shiftedB b m k‖ < 1) :
    Summable
      (fun p : ℕ × ℕ =>
        ∫ x : ℝ, ‖rawTerm a b m k p x‖ ∂volume) := by
  have h :=
    (doubleTerm_norm_summable
      (shiftedA a m k) (shiftedB b m k) (nome k)
      hQ hA hB).mul_left
        (Real.sqrt Real.pi * Real.exp (m ^ 2))
  simpa only [rawTerm_integral_norm] using h

/-! ## Integral/tsum interchange -/

private theorem integral_tsum_raw
    (a b : ℂ) (m k : ℝ)
    (hQ : ‖nome k‖ < 1)
    (hA : ‖shiftedA a m k‖ < 1)
    (hB : ‖shiftedB b m k‖ < 1) :
    (∫ x : ℝ,
      (∑' p : ℕ × ℕ, rawTerm a b m k p x)
      ∂volume) =
      ∑' p : ℕ × ℕ,
        ∫ x : ℝ, rawTerm a b m k p x ∂volume := by
  have hi :
      ∀ p : ℕ × ℕ, Integrable (rawTerm a b m k p) :=
    fun p => rawTerm_integrable a b m k p
  have hs :=
    rawL1_summable a b m k hQ hA hB
  rw [integral_tsum_of_summable_integral_norm hi hs]

private theorem tsum_raw_integrals
    (a b : ℂ) (m k : ℝ) :
    (∑' p : ℕ × ℕ,
      ∫ x : ℝ, rawTerm a b m k p x ∂volume) =
      Real.sqrt Real.pi * Complex.exp (m ^ 2) *
        (∑' p : ℕ × ℕ,
          doubleTerm
            (shiftedA a m k) (shiftedB b m k) (nome k) p) := by
  calc
    (∑' p : ℕ × ℕ,
      ∫ x : ℝ, rawTerm a b m k p x ∂volume) =
        ∑' p : ℕ × ℕ,
          (Real.sqrt Real.pi * Complex.exp (m ^ 2)) *
            doubleTerm
              (shiftedA a m k) (shiftedB b m k) (nome k) p := by
      apply tsum_congr
      intro p
      exact rawTerm_integral a b m k p
    _ =
        Real.sqrt Real.pi * Complex.exp (m ^ 2) *
          (∑' p : ℕ × ℕ,
            doubleTerm
              (shiftedA a m k) (shiftedB b m k) (nome k) p) := by
      rw [tsum_mul_left]

/-! ## Evaluation of the double q-series -/

private theorem doubleTerm_row_rewrite
    (A B Q : ℂ) (n l : ℕ) :
    doubleTerm A B Q (n, l) =
      qBinomialTerm 0 Q A n *
        qBinomialTerm 0 Q (B * Q ^ n) l := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

private theorem row_tsum
    (A B Q : ℂ)
    (hQ : ‖Q‖ < 1) (hB : ‖B‖ < 1)
    (n : ℕ) :
    (∑' l : ℕ, doubleTerm A B Q (n, l)) =
      qBinomialTerm B Q A n /
        qPochhammerInfinity B Q := by
  have hz : ‖B * Q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hpow : ‖Q‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg Q) hQ.le
    calc
      ‖B‖ * ‖Q‖ ^ n ≤ ‖B‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg B)
      _ = ‖B‖ := by ring
      _ < 1 := hB

  have hcross :=
    qBinomialTheorem_crossMultiplied
      0 Q (B * Q ^ n) hQ hz
  have hzero :
      qPochhammerInfinity (0 * (B * Q ^ n)) Q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hcross

  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift B Q hQ n
  have hPB :
      qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one B Q hB hQ

  have h₁ :
      (∑' l : ℕ, doubleTerm A B Q (n, l)) =
        qBinomialTerm 0 Q A n *
          qBinomialSeries 0 Q (B * Q ^ n) := by
    calc
      (∑' l : ℕ, doubleTerm A B Q (n, l)) =
          ∑' l : ℕ,
            qBinomialTerm 0 Q A n *
              qBinomialTerm 0 Q (B * Q ^ n) l := by
        apply tsum_congr
        intro l
        exact doubleTerm_row_rewrite A B Q n l
      _ =
          qBinomialTerm 0 Q A n *
            qBinomialSeries 0 Q (B * Q ^ n) := by
        rw [qBinomialSeries, tsum_mul_left]

  have h₂ :
      qBinomialTerm 0 Q A n *
        qBinomialSeries 0 Q (B * Q ^ n) =
        qBinomialTerm B Q A n /
          qPochhammerInfinity B Q := by
    have h₃ :
        (qBinomialTerm 0 Q A n *
              qBinomialSeries 0 Q (B * Q ^ n)) *
            (Upstream.finiteQPoch B Q n *
              qPochhammerInfinity (B * Q ^ n) Q) =
          Upstream.finiteQPoch B Q n *
            qBinomialTerm 0 Q A n := by
      calc
        (qBinomialTerm 0 Q A n *
              qBinomialSeries 0 Q (B * Q ^ n)) *
            (Upstream.finiteQPoch B Q n *
              qPochhammerInfinity (B * Q ^ n) Q) =
          Upstream.finiteQPoch B Q n *
            (qBinomialTerm 0 Q A n *
              (qPochhammerInfinity (B * Q ^ n) Q *
                qBinomialSeries 0 Q (B * Q ^ n))) := by
          ring
        _ =
          Upstream.finiteQPoch B Q n *
            qBinomialTerm 0 Q A n := by
          rw [hcross]
          ring
    have h₄ :
        (qBinomialTerm 0 Q A n *
              qBinomialSeries 0 Q (B * Q ^ n)) *
            qPochhammerInfinity B Q =
          qBinomialTerm B Q A n := by
      calc
        (qBinomialTerm 0 Q A n *
              qBinomialSeries 0 Q (B * Q ^ n)) *
            qPochhammerInfinity B Q =
          (qBinomialTerm 0 Q A n *
                qBinomialSeries 0 Q (B * Q ^ n)) *
            (Upstream.finiteQPoch B Q n *
              qPochhammerInfinity (B * Q ^ n) Q) := by
          rw [hsplit]
        _ = Upstream.finiteQPoch B Q n *
            qBinomialTerm 0 Q A n := by
          rw [h₃]
        _ = qBinomialTerm B Q A n := by
          rw [← qBinomialTerm_finite_mul_zero]
    rw [eq_div_iff hPB]
    exact h₄
  rw [h₁, h₂]

private theorem doubleSeries_eq_product
    (A B Q : ℂ)
    (hQ : ‖Q‖ < 1) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    (∑' p : ℕ × ℕ, doubleTerm A B Q p) =
      qPochhammerInfinity (A * B) Q /
        (qPochhammerInfinity A Q *
          qPochhammerInfinity B Q) := by
  have hsum :=
    doubleTerm_summable A B Q hQ hA hB
  have hPB :
      qPochhammerInfinity B Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one B Q hB hQ
  have hPA :
      qPochhammerInfinity A Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one A Q hA hQ
  calc
    (∑' p : ℕ × ℕ, doubleTerm A B Q p) =
        ∑' n : ℕ, ∑' l : ℕ, doubleTerm A B Q (n, l) :=
      hsum.tsum_prod
    _ =
        ∑' n : ℕ,
          qBinomialTerm B Q A n /
            qPochhammerInfinity B Q := by
      apply tsum_congr
      intro n
      exact row_tsum A B Q hQ hB n
    _ =
        (∑' n : ℕ, qBinomialTerm B Q A n) /
          qPochhammerInfinity B Q := by
      rw [tsum_div_const]
    _ =
        qBinomialSeries B Q A /
          qPochhammerInfinity B Q := by
      rw [qBinomialSeries]
    _ =
        (qPochhammerInfinity (B * A) Q /
            qPochhammerInfinity A Q) /
          qPochhammerInfinity B Q := by
      rw [qBinomialTheorem B Q A hQ hA]
    _ =
        qPochhammerInfinity (A * B) Q /
          (qPochhammerInfinity A Q *
            qPochhammerInfinity B Q) := by
      rw [mul_comm B A, div_div]

/-! ## Corrected Askey identity -/

/--
The analytically valid equality on the domain needed by the double-series
proof.
-/
theorem analytic_identity
    (a b : ℂ) (m k : ℝ)
    (hdom : AnalyticDomain a b m k) :
    (∫ x : ℝ, sourceIntegrand a b m k x ∂volume) =
      targetValue a b m k := by
  rcases hdom with ⟨hk, hA, hB⟩
  have hQ := nome_norm_lt_one k hk

  calc
    (∫ x : ℝ, sourceIntegrand a b m k x ∂volume) =
        ∫ x : ℝ,
          (∑' p : ℕ × ℕ, rawTerm a b m k p x)
          ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall
        (fun x => sourceIntegrand_eq_tsum_raw a b m k hQ x)
    _ =
        ∑' p : ℕ × ℕ,
          ∫ x : ℝ, rawTerm a b m k p x ∂volume :=
      integral_tsum_raw a b m k hQ hA hB
    _ =
        Real.sqrt Real.pi * Complex.exp (m ^ 2) *
          (∑' p : ℕ × ℕ,
            doubleTerm
              (shiftedA a m k) (shiftedB b m k) (nome k) p) :=
      tsum_raw_integrals a b m k
    _ =
        Real.sqrt Real.pi * Complex.exp (m ^ 2) *
          (qPochhammerInfinity
              (shiftedA a m k * shiftedB b m k)
              (nome k) /
            (qPochhammerInfinity (shiftedA a m k) (nome k) *
              qPochhammerInfinity (shiftedB b m k) (nome k))) := by
      rw [doubleSeries_eq_product
        (shiftedA a m k) (shiftedB b m k) (nome k)
        hQ hA hB]
    _ = targetValue a b m k := by
      rw [shiftedA_mul_shiftedB a b m k]
      unfold targetValue shiftedA shiftedB nome
      ring

/--
Entry 16.1.4 on the corrected analytic domain.

The source assumptions are still the antecedent of literalStatement; hsource
is retained in the theorem interface to make the relation to the printed
statement explicit.  The additional AnalyticDomain hypothesis is the missing
analytic condition.
-/
theorem entry_16_1_4
    (a b : ℂ) (m k : ℝ)
    (_hsource : ‖a‖ < 1 ∧ ‖b‖ < 1)
    (hdom : AnalyticDomain a b m k) :
    literalStatement a b m k := by
  intro _
  simpa [sourceIntegrand, targetValue] using
    analytic_identity a b m k hdom

end RNotes.PartI.Chapter16.Entry_16_1_4_Proof


