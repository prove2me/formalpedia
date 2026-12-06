-- Prove2me | Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:57.341894+00:00
-- url     : https://prove2.me/theorems/4aa08b6b-e737-5003-a4fd-de541c42af9c
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_EulerTaylor
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_EulerTaylor` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_EulerTaylor of the rnote repository at 10f18208.

import Definitions.hex_ed.hex_a9.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerAnalytic
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED SOURCE CANDIDATE, NOT RUN.
The first import is the intended integration filename of the separately supplied
Entry_6_4_3_EulerAnalytic.UNCOMPILED.lean; it is not claimed already present in rnote.
Mathlib: 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
qseries: 5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1.
This finite-jet bridge uses no formal PowerSeries evaluation in the complex topology.
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open Filter
open scoped Topology BigOperators Polynomial

noncomputable def eulerPoly643 (N : ℕ) : ℂ[X] :=
  ∏ n ∈ Finset.range N, (1 - Polynomial.X ^ (n + 1))

/-- Analytic and algebraic iterated derivatives agree for polynomial evaluation. -/
theorem iteratedDeriv_polynomial_eval643 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun q : ℂ => p.eval q) =
      fun q => ((Polynomial.derivative^[k]) p).eval q := by
  induction k with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext q
      simp only [Polynomial.deriv, Function.iterate_succ_apply']

/-- At zero the kth derivative is k! times the kth polynomial coefficient. -/
theorem iteratedDeriv_polynomial_eval_zero643 (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun q : ℂ => p.eval q) 0 = (k.factorial : ℂ) * p.coeff k := by
  rw [iteratedDeriv_polynomial_eval643]
  dsimp
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

/-- Evaluation of the finite Euler polynomial is the finite analytic product. -/
theorem eulerPoly_eval643 (N : ℕ) :
    (fun q : ℂ => (eulerPoly643 N).eval q) = eulerFinite643 N := by
  funext q
  simp [eulerPoly643, eulerFinite643]
  induction N with
  | zero =>
      simp
  | succ N ih =>
      simp_all [Finset.prod_range_succ, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul]

/-- The ordinary polynomial-to-power-series inclusion preserves this finite product. -/
theorem eulerPoly_coe643 (N : ℕ) :
    (eulerPoly643 N : PowerSeries ℂ) =
      ∏ n ∈ Finset.range N, ((1 : PowerSeries ℂ) - PowerSeries.X ^ (n + 1)) := by
  induction N with
  | zero => simp [eulerPoly643]
  | succ N ih =>
      simpa only [eulerPoly643, Finset.prod_range_succ, Polynomial.coe_mul,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using
        congrArg (fun p : PowerSeries ℂ => p * (1 - PowerSeries.X ^ (N + 1))) ih

/-- Finite analytic jets stabilize to the existing formal Euler coefficients. -/
theorem eulerFinite_iteratedDeriv_zero_eq643 (k N : ℕ) (hkN : k < N) :
    iteratedDeriv k (eulerFinite643 N) 0 =
      (k.factorial : ℂ) * PowerSeries.coeff k
        (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ) := by
  rw [← eulerPoly_eval643, iteratedDeriv_polynomial_eval_zero643]
  congr 1
  rw [← Polynomial.coeff_coe, eulerPoly_coe643,
    ← RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
      ℂ k N hkN]

/-- The derivative-limit theorem now identifies every infinite-product jet. -/
theorem eulerDisk_iteratedDeriv_zero643 (k : ℕ) :
    iteratedDeriv k eulerDisk643 0 =
      (k.factorial : ℂ) * PowerSeries.coeff k
        (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ) := by
  have heq : (fun N : ℕ => iteratedDeriv k (eulerFinite643 N) 0) =ᶠ[atTop]
      (fun _ : ℕ => (k.factorial : ℂ) * PowerSeries.coeff k
        (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ)) := by
    filter_upwards [eventually_gt_atTop k] with N hN
    exact eulerFinite_iteratedDeriv_zero_eq643 k N hN
  apply tendsto_nhds_unique (eulerFinite_iteratedDeriv_zero_tendsto643 k)
  exact tendsto_const_nhds.congr' heq.symm

/-- Taylor coefficient equality, the central Euler representation bridge. -/
theorem eulerDisk_taylorCoeff643 (k : ℕ) :
    iteratedDeriv k eulerDisk643 0 / (k.factorial : ℂ) =
      PowerSeries.coeff k (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ) := by
  rw [eulerDisk_iteratedDeriv_zero643]
  have hk : (k.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hk]

/-- The actual analytic HasSum realization, now obtained from the Taylor theorem. -/
theorem hasSum_qPochInfPS_complex643 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => PowerSeries.coeff n
      (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ) * q ^ n) (eulerDisk643 q) := by
  have hq' : q ∈ Metric.ball (0 : ℂ) 1 := by simpa using hq
  have hsum := Complex.hasSum_taylorSeries_on_ball eulerDisk_differentiableOn643 hq'
  convert hsum using 1 <;> (try rfl)
  funext n
  rw [← eulerDisk_taylorCoeff643 n]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The rational formal Euler series realizes the same analytic product. -/
theorem hasSum_qPochInfPS643 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ =>
      ↑(PowerSeries.coeff n (RNotesQseries.PartIV.Ch19.qPochInfPS ℚ)) * q ^ n)
      (eulerDisk643 q) := by
  have hc (n : ℕ) :
      PowerSeries.coeff n (RNotesQseries.PartIV.Ch19.qPochInfPS ℂ) =
        ↑(PowerSeries.coeff n (RNotesQseries.PartIV.Ch19.qPochInfPS ℚ)) := by
    rw [← RNotesQseries.PartIV.Ch19.map_qPochInfPS (algebraMap ℚ ℂ),
      PowerSeries.coeff_map]
    rfl
  simpa only [hc] using hasSum_qPochInfPS_complex643 q hq

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


