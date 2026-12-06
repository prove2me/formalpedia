-- Prove2me | Definitions.hex_78.hex_a5.Def_RNotes_PartII_Chapter06_Entry_6_4_6
-- name    : RNotes_PartII_Chapter06_Entry_6_4_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:14:40.719623+00:00
-- url     : https://prove2.me/theorems/78a59936-17d2-51ed-ab3b-e4933902a8ac
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_6
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_6 of the rnote repository at 10f18208.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 6.4.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.4.6,
notebook page 4, printed pages 132--133, and one-based full-volume PDF pages
140--141.  The source kind is a printed summability identity, formula
(6.4.5), followed by a proof-level Abel regularization.  Its source
identifier is `AB-LN-P2-C06-ENTRY-06.04.06-P01`.  The literal display sums
over `n = 0,1,2,...`, assumes `a ≠ 0`, and uses the chapter disk `‖q‖ < 1`;
these are recorded by `printedDomain`.

The source describes the displayed left series as nonconvergent, then
inserts `(-t)^n` and lets real `t → 1⁻`. This statement is a warning against
an unrestricted ordinary-sum interpretation, not a pointwise claim that
every parameter yields divergence: a zero numerator factor can terminate
the series. Thus the ordinary-series
reading has a `SOURCE-GAP`/summability caveat, while the printed formula and
its variables are `SOURCE-VERIFIED` at the statement layer.  No transcription
ambiguity, formula correction, or source omission was found.  The
`regularizedLeftSeries` definition records exactly the source's inserted
factor but makes no unproved limiting assertion. The `abelStatement`
proposition specifies this exact one-sided evaluation,
without asserting it. The proved ordinary-divergence certificate below
explains why the totalized `literalStatement` cannot replace that proposition.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_6

open RNotes
open scoped BigOperators

noncomputable section

/-- The stable source identifier for the candidate at notebook p. 4, printed
pp. 132--133 (one-based full-volume PDF pp. 140--141).  The source kind is a
printed summability identity with an Abel-regularized proof passage; its
status is `SOURCE-FORMAL-DIVERGENT`/`SOURCE-VERIFIED` for the displayed
variables, with no formula correction or source omission recorded. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.04.06-P01"

/-- The source conditions `‖q‖ < 1` and `a ≠ 0`, with the summation index
`n` ranging over the nonnegative integers. -/
def printedDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0

/-- The literal left summand of formula (6.4.5), source ID
`AB-LN-P2-C06-ENTRY-06.04.06-P01`, notebook p. 4, printed p. 132, PDF
p. 140, retaining both finite q-Pochhammer factors exactly as printed. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-(q / a)) q n /
    Upstream.finiteQPoch q (q ^ 2) (n + 1)

/-- The totalized Lean transcription of the quotient series written on the
left of (6.4.5).  The source explicitly says this series is not convergent,
so this value is not an ordinary-convergence claim. -/
noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

/-- The literal right summand of formula (6.4.5), source ID
`AB-LN-P2-C06-ENTRY-06.04.06-P01`, notebook p. 4, printed p. 132, PDF
p. 140, including the negative power `a^(-n-1)` used by the source.  The
exponent is an integer so the source's reciprocal notation is not replaced
by a guessed value at `a = 0`. -/
noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      (a ^ n + a ^ (-(n : ℤ) - 1)) *
      q ^ (n * (n + 1) / 2)

/-- The right-hand series in formula (6.4.5), with `n = 0,1,2,...`; its
source locator is notebook p. 4, printed p. 132, PDF p. 140. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- The totalized displayed formula (6.4.5), source ID
`AB-LN-P2-C06-ENTRY-06.04.06-P01`, notebook p. 4, printed p. 132 (PDF p.
140), with the regularization discussion on printed p. 133 (PDF p. 141).
The implication retains the source condition `a ≠ 0` and the chapter disk,
but this declaration is not a convergence or summability proof. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  printedDomain a q →
    (1 + 1 / a) * literalLeftSeries a q =
      (1 / 2 : ℂ) * literalRightSeries a q

/-- The source's regularized left summand, source ID
`AB-LN-P2-C06-ENTRY-06.04.06-P01`, notebook p. 4, printed pp. 132--133 (PDF
pp. 140--141): only `(-1)^n` in the literal display is replaced by `(-t)^n`.
Here `t` is real because the source takes the one-sided limit `t → 1⁻`; no
convergence or limit theorem is asserted. -/
noncomputable def regularizedLeftTerm (a q : ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-(q / a)) q n *
      (-(t : ℂ)) ^ n /
    Upstream.finiteQPoch q (q ^ 2) (n + 1)

/-- The `t`-regularized family explicitly introduced by the source on printed
p. 132 (PDF p. 140) before the limit discussion on printed p. 133 (PDF p.
141). -/
noncomputable def regularizedLeftSeries (a q : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, regularizedLeftTerm a q t n

/-- The source-faithful Abel interpretation of formula (6.4.5), with the
printed prefactor retained outside the regularized series. The one-sided
filter uses real `t < 1`; it is eventually contained in `0 ≤ t < 1`.
This proposition is intended under `printedDomain a q`. It asserts a limit
of the source family, not a value of its possibly divergent endpoint `tsum`
and not the distinct Bailey-boundary regularization. No evaluation theorem
is assumed here. -/
noncomputable def abelStatement (a q : ℂ) : Prop :=
  Filter.Tendsto
    (fun t : ℝ => (1 + 1 / a) * regularizedLeftSeries a q t)
    (nhdsWithin 1 (Set.Iio 1))
    (nhds ((1 / 2 : ℂ) * literalRightSeries a q))

/-! ## Ordinary divergence certificate -/

private theorem finiteQPoch_zero_zero (n : ℕ) :
    Upstream.finiteQPoch (0 : ℂ) 0 n = 1 := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih]
      simp

/-- At `a = 1,q = 0`, every finite q-Pochhammer factor in the printed
left summand is one, so the summand is the Grandi sequence. -/
theorem literalLeftTerm_one_zero (n : ℕ) :
    literalLeftTerm 1 0 n = (-1 : ℂ) ^ n := by
  rw [literalLeftTerm]
  norm_num only [one_mul, mul_zero, neg_zero, pow_two]
  rw [finiteQPoch_zero_zero, finiteQPoch_zero_zero]
  norm_num

/-- The specialization used by the term test lies in the source's printed
`a ≠ 0`, `‖q‖ < 1` domain. -/
theorem printedDomain_one_zero : printedDomain 1 0 := by
  norm_num [printedDomain]

/-- The ordinary left series is already divergent at a source-admissible
specialization.  Thus the source's subsequent Abel factor is mathematically
necessary; this certificate says nothing about the regularized limit. -/
theorem literalLeftTerm_one_zero_not_summable :
    ¬ Summable (literalLeftTerm 1 0) := by
  intro hs
  have ht : Filter.Tendsto (fun n : ℕ => ‖literalLeftTerm 1 0 n‖)
      Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ ‖literalLeftTerm 1 0 n‖ :=
    Filter.Eventually.of_forall fun n => by
      rw [literalLeftTerm_one_zero, norm_pow]
      norm_num
  have hone : Filter.Tendsto (fun _n : ℕ => (1 : ℝ))
      Filter.atTop (nhds 1) := tendsto_const_nhds
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hone ht hbound
  norm_num at this

/-- Explicit blocker metadata: the source declares the displayed left series
nonconvergent, so the ordinary quotient reading is not source-valid. -/
def sourceLeftSeriesDiverges : Bool :=
  true

end

end RNotes.PartII.Chapter06.Entry_6_4_6


