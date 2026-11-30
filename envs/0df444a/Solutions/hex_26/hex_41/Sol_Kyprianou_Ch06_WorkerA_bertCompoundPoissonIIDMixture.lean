-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:40:08.304397+00:00
-- url     : https://prove2.me/submissions/bd2c2044-9b92-4a9a-8a48-9ec53fc59593

import Theorems.hex_70.hex_a1.Thm_Kyprianou_Ch03_momentCPCharPowV1
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- The convolution powers of a probability measure have the iid finite-sum law. -/
theorem bert_convPow_product (F : Measure Real) [IsProbabilityMeasure F] (n : Nat) :
    KSATSingleFlip.Connect.convPow F n =
      (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i) := by
  have hf (k : Nat) : IsFiniteMeasure (KSATSingleFlip.Connect.convPow F k) := by
    induction k with
    | zero => simp [KSATSingleFlip.Connect.convPow]; infer_instance
    | succ k ih =>
      letI := ih
      change IsFiniteMeasure (F.conv (KSATSingleFlip.Connect.convPow F k))
      infer_instance
  letI := hf n
  apply Measure.ext_of_charFun
  funext q
  rw [Kyprianou.Ch03.momentCPCharPowV1, charFun_map_sum_pi_eq_prod]
  simp

/-- Scaling the intensity scales its convolution powers by the corresponding power. -/
theorem bert_convPow_smul (F : Measure Real) [IsProbabilityMeasure F] (r : NNReal)
    (n : Nat) : KSATSingleFlip.Connect.convPow ((r : ENNReal) • F) n =
      (r : ENNReal)^n • KSATSingleFlip.Connect.convPow F n := by
  have hprob (k : Nat) : IsProbabilityMeasure (KSATSingleFlip.Connect.convPow F k) := by
    rw [bert_convPow_product F k]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  induction n with
  | zero => simp [KSATSingleFlip.Connect.convPow]
  | succ n ih =>
    letI := hprob n
    change ((r : ENNReal) • F).conv
      (KSATSingleFlip.Connect.convPow ((r : ENNReal) • F) n) =
      (r : ENNReal)^(n+1) • F.conv (KSATSingleFlip.Connect.convPow F n)
    rw [ih, Measure.conv_smul_right, Measure.conv_smul_left, smul_smul,pow_succ]

/-- The finite compound Poisson distribution is a Poisson mixture of iid mark sums. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F] (r : NNReal) :
    KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F) =
      Measure.sum (fun n : Nat => poissonMeasure r {n} •
        (Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i)) := by
  have hu : ((r : ENNReal) • F) univ = (r : ENNReal) := by
    simp [Measure.smul_apply]
  unfold KSATSingleFlip.Connect.compoundPoisson
  rw [if_neg (by rw [hu]; exact ENNReal.coe_ne_top),hu]
  congr 1
  funext n
  rw [bert_convPow_smul F r n,smul_smul,bert_convPow_product F n,
    poissonMeasure_singleton,ENNReal.coe_toReal]
  congr 1
  have hr : (r : ENNReal) = ENNReal.ofReal (r : Real) := ENNReal.ofReal_coe_nnreal.symm
  rw [hr,← ENNReal.ofReal_pow r.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring
