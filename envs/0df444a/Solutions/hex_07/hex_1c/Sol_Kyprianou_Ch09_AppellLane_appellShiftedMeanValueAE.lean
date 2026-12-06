-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.appellShiftedMeanValueAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:35:50.261585+00:00
-- url     : https://prove2.me/submissions/2b40e3cb-ccec-4b85-ad2e-dea0be363301

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
import Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic
import Theorems.hex_f1.hex_75.Thm_Kyprianou_Ch09_certificate_result_9_8_corrected

set_option autoImplicit false
open MeasureTheory Filter Polynomial

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q) (x : ℝ) :
    Integrable (fun w => (Q n).eval (x + Y w)) P ∧
      (∫ w, (Q n).eval (x + Y w) ∂P) = x ^ n := by
  let hpow := Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments P Y n Q hQ
  have hY : AEMeasurable Y P := by simpa using (hpow 1 hn).aemeasurable
  have hdeg := (Kyprianou.Ch09.stageC_result_9_10_monic n Q hQ.1 hQ.2.1 hn).2.1
  have hshift (j : ℕ) (hj : j ≤ n) : Integrable (fun w => (x + Y w) ^ j) P := by
    simp only [add_pow]
    apply integrable_finsetSum
    intro k _
    have hi : Integrable (fun w => (x ^ k * (j.choose k : ℝ)) * (Y w) ^ (j-k)) P :=
      (hpow (j - k) ((Nat.sub_le _ _).trans hj)).const_mul _
    exact hi.congr (Eventually.of_forall fun w => by dsimp; ring)
  constructor
  · have hdeg' : (Q n).natDegree < n + 1 := by rw [hdeg]; exact Nat.lt_succ_self n
    simp only [Polynomial.eval_eq_sum_range' hdeg']
    apply integrable_finsetSum
    intro j hj
    exact (hshift j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _
  · let Z := hY.mk Y
    have hZY : Y =ᵐ[P] Z := hY.ae_eq_mk
    have hZnonneg : ∀ᵐ w ∂P, 0 ≤ Z w := by
      filter_upwards [hY0, hZY] with w hw he
      rwa [← he]
    have hZpow : Integrable (fun w => (Z w) ^ n) P :=
      (hpow n le_rfl).congr (hZY.mono fun _ h => congrArg (fun y => y ^ n) h)
    have hZQ : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        Integrable (fun w => (Q k).eval (Z w)) P ∧
        (∫ w, (Q k).eval (Z w) ∂P) = 0 := by
      intro k hk1 hkn
      have heq : (fun w => (Q k).eval (Y w)) =ᵐ[P] (fun w => (Q k).eval (Z w)) :=
        hZY.mono fun _ h => congrArg (Q k).eval h
      exact ⟨(hQ.2.2 k hk1 hkn).1.congr heq,
        (integral_congr_ae heq).symm.trans (hQ.2.2 k hk1 hkn).2⟩
    have hz := Kyprianou.Ch09.certificate_result_9_8_corrected P Z hY.measurable_mk n hn
      hZnonneg hZpow Q hQ.1 (by simpa [Nat.cast_add, Nat.cast_one] using hQ.2.1) hZQ x
    calc
      _ = ∫ w, (Q n).eval (x + Z w) ∂P := integral_congr_ae
        (hZY.mono fun _ h => congrArg (fun y => (Q n).eval (x+y)) h)
      _ = _ := hz
