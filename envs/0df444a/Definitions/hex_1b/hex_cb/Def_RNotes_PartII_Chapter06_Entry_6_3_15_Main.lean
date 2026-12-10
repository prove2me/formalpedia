-- Prove2me | Definitions.hex_1b.hex_cb.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Main
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Main
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:49:18.044568+00:00
-- url     : https://prove2.me/theorems/1bcb0292-1f88-529c-a168-a4997919e8a4
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Main
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Main` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Main of the rnote repository at 968ff9e5.

import Definitions.hex_81.hex_db.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Remainder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The common parameterized producer for Entries 6.3.9 and 6.3.15

The finite parameter recurrence and the explicit moving-tail bound yield
an equality of actual absolutely convergent series. Neither a product nor
a forcing factor is cancelled. Zero base is evaluated independently.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Main
open RNotes Filter Entry_6_3_15_Certificate Entry_6_3_15_Analytic Entry_6_3_15_Iteration
open Entry_6_6_1_Certificate (leftTail rightTail thetaProduct)
open scoped BigOperators Topology

/-- A general polynomial-exponent Gaussian majorant for the two theta rows. -/
theorem monomial_summable (a q : ℂ) (hq : ‖q‖ < 1) (k : ℕ)
    (e : ℕ → ℕ) (he : ∀ n,n^2 ≤ e n) : Summable (fun n => a^(k*n)*q^(e n)) := by
  apply (Chapter04.Entry_4_2_1.summable_pow_mul_square (‖a‖^k) q (by positivity) hq).of_norm_bounded
  intro n
  simp only [norm_mul,norm_pow]
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)) (by positivity)

/-- Both pieces of the first row have quadratic decay on the full parameter plane. -/
theorem phiTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) : Summable (phiTerm a q) := by
  have h1 := monomial_summable a q hq 2 (fun n => 2*n^2+n) (by intro n; (try dsimp); omega)
  have h2 := (monomial_summable a q hq 2 (fun n => (2*n^2+n)+(2*n+1)) (by intro n; (try dsimp); omega)).mul_left a
  apply (h1.sub h2).congr
  intro n
  simp only [phiTerm,pow_add]
  ring

/-- Both pieces of the cubic correction have Gaussian decay without parameter smallness. -/
theorem psiTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) : Summable (psiTerm a q) := by
  have h1 := monomial_summable a q hq 3 (fun n => 3*n^2+2*n) (by intro n; (try dsimp); omega)
  have h2 := (monomial_summable a q hq 3 (fun n => (3*n^2+2*n)+(2*n+1)) (by intro n; (try dsimp); omega)).mul_left a
  apply (h1.sub h2).congr
  intro n
  simp only [psiTerm,pow_add]
  ring

/-- The full-tail identity follows by limits of exact even finite iterations. -/
theorem parameter_identity_of_ne_zero (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    continuedSeries a q=thetaProduct a (q^2)*(∑' n,phiTerm a q n)-
      a*oddProduct q*(∑' n,psiTerm a q n) := by
  have hsub : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hf := (((phiTerm_summable a q hq).hasSum.tendsto_sum_nat).comp hsub).const_mul (thetaProduct a (q^2))
  have hg := (((psiTerm_summable a q hq).hasSum.tendsto_sum_nat).comp hsub).const_mul (a*oddProduct q)
  have hr := Entry_6_3_15_Remainder.remainder_tendsto_zero a q ha hq hq0
  have ht := (hf.sub hg).add hr
  simp only [add_zero] at ht
  apply tendsto_nhds_unique _ ht
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.of_forall
  intro N
  have hi := finite_iteration a q ha hq hq0 (2*N)
  first | exact hi | (have hsimpa_aux := hi; simp only [← pow_mul,show 2*(2*N)=2*(2*N) from rfl] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hi; simp only [← pow_mul,show 2*(2*N)=2*(2*N) from rfl] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [← pow_mul,show 2*(2*N)=2*(2*N) from rfl] using hi

/-- At zero base the three series have only their zeroth term. -/
theorem parameter_identity_zero (a : ℂ) :
    continuedSeries a 0=thetaProduct a (0^2)*(∑' n,phiTerm a 0 n)-
      a*oddProduct 0*(∑' n,psiTerm a 0 n) := by
  have hF : continuedSeries a 0=1 := by
    unfold continuedSeries
    rw [tsum_eq_single 0]
    · simp [continuedTerm,oddPrefix,leftTail,rightTail,qPochhammerInfinity,qPochhammerFactor]
    · intro n hn
      simp [continuedTerm,zero_pow hn]
  have hp : (∑' n,phiTerm a 0 n)=1 := by
    rw [tsum_eq_single 0]
    · simp [phiTerm]
    · intro n hn
      have he : 2*n^2+n≠0 := by omega
      simp [phiTerm,zero_pow he]
  have hs : (∑' n,psiTerm a 0 n)=1 := by
    rw [tsum_eq_single 0]
    · simp [psiTerm]
    · intro n hn
      have he : 3*n^2+2*n≠0 := by omega
      simp [psiTerm,zero_pow he]
  rw [hF,hp,hs]
  simp [thetaProduct,oddProduct,qPochhammerInfinity,qPochhammerFactor]

/-- The shared true producer, including zero base and all nonzero complex parameters. -/
theorem parameter_identity (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    continuedSeries a q=thetaProduct a (q^2)*(∑' n,phiTerm a q n)-
      a*oddProduct q*(∑' n,psiTerm a q n) := by
  by_cases hq0 : q=0
  · subst q
    exact parameter_identity_zero a
  · exact parameter_identity_of_ne_zero a q ha hq hq0

end RNotes.PartII.Chapter06.Entry_6_3_15_Main


