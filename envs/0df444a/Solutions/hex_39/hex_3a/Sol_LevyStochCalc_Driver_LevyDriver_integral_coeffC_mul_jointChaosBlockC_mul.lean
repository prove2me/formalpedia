-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.integral_coeffC_mul_jointChaosBlockC_mul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:37:57.687939+00:00
-- url     : https://prove2.me/submissions/aa657526-66db-48c3-8ace-454e59c0faca

import Definitions.hex_c6.hex_31.Def_LevyStochCalc_Driver_JointChaosComplex_F000
import Theorems.hex_ec.hex_13.Thm_LevyStochCalc_Driver_LevyDriver_integral_coeffC_mul_jointChaosStep_mul
import Theorems.hex_03.hex_61.Thm_LevyStochCalc_Driver_LevyDriver_memLp_two_jointChaosStep
namespace LevyStochCalc.Driver.LevyDriver
open MeasureTheory ProbabilityTheory LevyStochCalc.Probability LevyStochCalc.Poisson Finset
open scoped NNReal ENNReal
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
theorem _root_.solution (D : LevyDriver.{u, v, w} P d ν) (j : Fin d)
    {a b : ℝ≥0} (hab : a < b) {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    {Q : Ω → ℂ} (hQ : StronglyMeasurable[D.filtration (a : ℝ)] Q) {Cb : ℝ}
    (hQb : ∀ ω, ‖Q ω‖ ≤ Cb) (c c' : ℕ × ℕ → ℂ) (e e' : ℕ) :
    ∫ ω, Q ω * (jointChaosBlockC D j a b A c e ω * jointChaosBlockC D j a b A c' e' ω) ∂P
      = (∫ ω, Q ω ∂P) * (if e = e' then ∑ p ∈ antidiagonal e, c p * c' p
          * ((((p.1.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ p.1)
              * ((p.2.factorial : ℝ) * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ p.2) : ℝ) : ℂ)
        else 0) := by
  classical
  have hm : (D.filtration (a : ℝ) : MeasurableSpace Ω) ≤ ‹MeasurableSpace Ω› := D.filtration.le _
  set F : ℕ × ℕ → ℕ × ℕ → Ω → ℂ := fun p q ω => (c p * c' q)
    * (Q ω * ((D.jointChaosStep j p.1 p.2 a b A ω
        * D.jointChaosStep j q.1 q.2 a b A ω : ℝ) : ℂ)) with hF
  have hJJ : ∀ p q : ℕ × ℕ, Integrable (fun ω => D.jointChaosStep j p.1 p.2 a b A ω
      * D.jointChaosStep j q.1 q.2 a b A ω) P := fun p q =>
    (D.memLp_two_jointChaosStep j hab.le hA hAν p.1 p.2).integrable_mul
      (D.memLp_two_jointChaosStep j hab.le hA hAν q.1 q.2)
  have hQJ : ∀ p q : ℕ × ℕ, Integrable (fun ω => Q ω
      * ((D.jointChaosStep j p.1 p.2 a b A ω
          * D.jointChaosStep j q.1 q.2 a b A ω : ℝ) : ℂ)) P := fun p q =>
    ((hJJ p q).ofReal).bdd_mul (hQ.mono hm).aestronglyMeasurable
      (Filter.Eventually.of_forall hQb)
  have hterm : ∀ p q : ℕ × ℕ, Integrable (F p q) P := fun p q => (hQJ p q).const_mul _
  have hexp : (fun ω => Q ω * (jointChaosBlockC D j a b A c e ω
      * jointChaosBlockC D j a b A c' e' ω))
      = fun ω => ∑ p ∈ antidiagonal e, ∑ q ∈ antidiagonal e', F p q ω := by
    funext ω
    simp only [jointChaosBlockC]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hF]
    push_cast
    ring
  have hinner : ∀ p q : ℕ × ℕ, ∫ ω, F p q ω ∂P
      = (c p * c' q) * ((∫ ω, Q ω ∂P)
          * (((if p.1 = q.1 then (p.1.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ p.1 else 0)
            * (if p.2 = q.2 then (p.2.factorial : ℝ)
                * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ p.2 else 0) : ℝ) : ℂ)) := by
    intro p q
    rw [hF, integral_const_mul,
      D.integral_coeffC_mul_jointChaosStep_mul j hab hA hAν hQ hQb p.1 p.2 q.1 q.2]
  rw [hexp, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hterm p q]
  have hstep : ∀ p ∈ antidiagonal e, (∫ ω, ∑ q ∈ antidiagonal e', F p q ω ∂P)
      = ∑ q ∈ antidiagonal e', ∫ ω, F p q ω ∂P :=
    fun p _ => integral_finsetSum (antidiagonal e') (f := F p) fun q _ => hterm p q
  rw [Finset.sum_congr rfl hstep]
  simp only [hinner]
  have hkill : ∀ p q : ℕ × ℕ, p ≠ q →
      (((if p.1 = q.1 then (p.1.factorial : ℝ) * ((b : ℝ) - (a : ℝ)) ^ p.1 else 0)
        * (if p.2 = q.2 then (p.2.factorial : ℝ)
            * (((b : ℝ) - (a : ℝ)) * (ν A).toReal) ^ p.2 else 0) : ℝ) : ℂ) = 0 := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext_iff.2 ⟨h1, h⟩)
      simp [h2]
    · simp [h1]
  by_cases hee : e = e'
  · subst hee
    rw [if_pos rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single_of_mem p hp fun q _ hqp => by
      rw [hkill p q (Ne.symm hqp), mul_zero, mul_zero]]
    simp
    ring
  · rw [if_neg hee, mul_zero]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have hpq : p ≠ q := by
      have hpe : p.1 + p.2 = e := by simpa using hp
      have hqe : q.1 + q.2 = e' := by simpa using hq
      intro h
      exact hee (by rw [← hpe, ← hqe, h])
    rw [hkill p q hpq, mul_zero, mul_zero]
end LevyStochCalc.Driver.LevyDriver
