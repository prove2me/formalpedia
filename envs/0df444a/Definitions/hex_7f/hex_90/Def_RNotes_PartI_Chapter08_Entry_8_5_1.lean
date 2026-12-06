-- Prove2me | Definitions.hex_7f.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1
-- name    : RNotes_PartI_Chapter08_Entry_8_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:19.08915+00:00
-- url     : https://prove2.me/theorems/7f90448a-ce11-5ec6-b537-e910ea5a20bc
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_5_1 of the rnote repository at 70aab5fc.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Part I, Entry 8.5.1

Source: Andrews--Berndt, printed pages 214--222 (one-based PDF pages
220--228), equations (8.5.1)--(8.5.3). Candidates:
`AB-LN-P1-C08-ENTRY-08.05.01-P01` and `...-P02`.
-/

namespace RNotes.PartI.Chapter08.Entry_8_5_1

open Filter

/-- The continued fraction `u_lambda` in (8.5.1), defined by finite
backwards approximants. -/
noncomputable def tail (lambda x : ℝ) : ℕ → ℕ → ℝ
  | 0, k => 1 + Real.exp ((lambda + k + 1) * x)
  | n + 1, k => 1 + Real.exp ((lambda + k + 1) * x) - 1 / tail lambda x n (k + 1)

noncomputable def u (lambda x : ℝ) : ℝ :=
  limUnder atTop (fun n => 1 / tail lambda x n 0)

/-- `AB-LN-P1-C08-ENTRY-08.05.01-P01`, the exact recurrence (8.5.2).
The source asserts it before giving the nonunique asymptotic solutions.

MASTER 2026-09-24: `0 < x` added. The continued fraction (8.5.1) is Ramanujan's
with q = e^(-x) (printed p. 214); for x < 0 the backward approximants
`1 / tail lambda x n 0` do not converge (lambda = 0.3, x = -0.01, n = 100..105:
0.912, 1.055, -74.7, 0.794, 0.937, 1.113), so `u` is an unspecified `limUnder`
value and the statement is not provable. For x > 0 it holds numerically
(x = 0.5, 0.01: the approximants are stable to 8 digits).

MASTER 2026-09-25 (second change): the two convergence premises added. Even for x > 0 the
continued fraction has isolated poles in lambda (lane A, RUN_LOG_laneA 2a74d82: x = 0.5 at
lambda* = -9.5450052881, -6.5137877512, -3.3592407846; x = 1 at -8.919, -5.918, -2.895),
where 1 / tail lambda x n 0 diverges to +-infinity and `u` is an unspecified `limUnder`
value, so the identity is not provable there. The premises state the convergence that the
printed notation presupposes (compare `Regular` in Entry 8.2.1). -/
noncomputable def part01LiteralStatement (lambda x : ℝ) : Prop :=
  0 < x →
    (∃ L : ℝ, Filter.Tendsto (fun n => 1 / tail lambda x n 0) Filter.atTop (nhds L)) →
    (∃ L : ℝ, Filter.Tendsto (fun n => 1 / tail (lambda - 1) x n 0) Filter.atTop (nhds L)) →
    u (lambda - 1) x ≠ 0 →
    u lambda x + 1 / u (lambda - 1) x = 1 + Real.exp (lambda * x)

/-- The coefficient of `x` in (8.5.3).  The constants are supplied by one
sequence `phi`, so they cannot vary with `lambda`.

MASTER 2026-10-01 (printed p. 214, PDF p. 220, rendered and read): the printed numerator is
`φ₁ + (λ²−1)(1/2 − (2/3)λφ₀ + (1/4)λ²φ₀²)`, all over `(1−λφ₀)²`; the previous transcription had
`φ₁` outside the fraction. With the old text the recurrence (8.5.2) fails at order x
(residual φ₀φ₁(2λφ₀−φ₀−2)/(1−λφ₀)², RUN_LOG_Entry851_part02.md); with the printed text the
x⁰, x¹, x² residuals are identically 0 (sympy). -/
noncomputable def linearCoefficient (lambda : ℝ) (phi : ℕ → ℝ) : ℝ :=
  (lambda + 1) / 2 +
    (phi 1 + (lambda ^ 2 - 1) *
        (1 / 2 - 2 / 3 * lambda * phi 0 + 1 / 4 * lambda ^ 2 * (phi 0) ^ 2)) /
      (1 - lambda * phi 0) ^ 2

/-- The complete coefficient of `x²` printed in (8.5.3).

MASTER 2026-10-01 (printed p. 214): the printed middle term is
`− [φ₂ + λ(λ²−1)(λ²−4)(1/45 − (1/36)λφ₀ + (1/112)(λ²+1/3)φ₀²)] / (1−λφ₀)²`; the previous
transcription had `φ₂` outside the fraction and a `+` sign on the λ(λ²−1)(λ²−4) term. -/
noncomputable def quadraticCoefficient (lambda : ℝ) (phi : ℕ → ℝ) : ℝ :=
  lambda * (lambda + 1) * (lambda + 2) / 12 -
    (phi 2 + lambda * (lambda ^ 2 - 1) * (lambda ^ 2 - 4) *
        (1 / 45 - 1 / 36 * lambda * phi 0 +
          1 / 112 * (lambda ^ 2 + 1 / 3) * (phi 0) ^ 2)) /
      (1 - lambda * phi 0) ^ 2 -
    lambda / (1 - lambda * phi 0) ^ 3 *
      (phi 1 + (lambda ^ 2 - 1) / 6 * (1 - 1 / 2 * lambda * phi 0)) ^ 2

/-- The complete constant, linear, and quadratic prefix of (8.5.3). -/
noncomputable def printedPrefix (lambda : ℝ) (phi : ℕ → ℝ) (x : ℝ) : ℝ :=
  1 - phi 0 / (1 - lambda * phi 0) +
    x * linearCoefficient lambda phi + x ^ 2 * quadraticCoefficient lambda phi

/-- A single solution family of (8.5.2) on the ordinary-quotient locus
determined by the leading terms at `lambda` and `lambda-1`. -/
noncomputable def RecurrenceSolution (phi : ℕ → ℝ)
    (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ lambda : ℝ,
    1 - lambda * phi 0 ≠ 0 → 1 - (lambda - 1) * phi 0 ≠ 0 →
      ∀ᶠ x in nhds 0,
        U (lambda - 1) x ≠ 0 ∧
          U lambda x + 1 / U (lambda - 1) x = 1 + Real.exp (lambda * x)

/-- `AB-LN-P1-C08-ENTRY-08.05.01-P02`: equation (8.5.3) through its
printed quadratic term.  An arbitrary sequence `phi` is chosen once, outside
the quantifier over `lambda`; the conclusion then supplies one common
solution family with those `lambda`-independent constants. -/
noncomputable def part02LiteralStatement : Prop :=
  ∀ phi : ℕ → ℝ, ∃ U : ℝ → ℝ → ℝ, RecurrenceSolution phi U ∧
    ∀ lambda : ℝ, 1 - lambda * phi 0 ≠ 0 →
      (fun x => U lambda x - printedPrefix lambda phi x)
        =o[nhds 0] (fun x : ℝ => x ^ 2)

/-- Equation (8.5.3) continues with an ellipsis and no general coefficient
law; the book also emphasizes that its solution constants are arbitrary. -/
def sourceOmission : String :=
  "Equation (8.5.3) prints terms only through x^2 and omits the general higher-order coefficient formula."

end RNotes.PartI.Chapter08.Entry_8_5_1


