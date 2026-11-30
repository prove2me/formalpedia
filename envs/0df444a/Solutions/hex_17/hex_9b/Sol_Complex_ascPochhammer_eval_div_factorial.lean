-- Prove2me | solution 1 for Complex.ascPochhammer_eval_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:37.041484+00:00
-- url     : https://prove2.me/submissions/592a7480-eb41-4f0e-b8ed-347ccb2406e5

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries

set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) = Ring.multichoose a n := by
  refine Eq.symm ?_
  apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n)).2
  rw [mul_comm]
  simpa [Polynomial.ascPochhammer_smeval_cast,
    Polynomial.ascPochhammer_smeval_eq_eval] using
      (Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n)
end Complex
