-- Prove2me | solution 1 for BernoulliLSI.entropy_chain_rule_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:13.649429+00:00
-- url     : https://prove2.me/submissions/d8797b91-10e7-4ba4-ad33-5e5a90679af0

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_70.hex_64.Thm_BernoulliLSI_integral_eq_integral_condMeanLast
import Theorems.hex_fe.hex_c5.Thm_BernoulliLSI_integral_flogf_decomp

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform (n + 1)) f =
    ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) +
    LogSobolev.entropy (bernoulliUniform n) (condMeanLast f) := by
  -- Unfold entropy on both sides
  unfold LogSobolev.entropy
  -- Use the integral decomposition lemmas
  rw [integral_flogf_decomp, integral_eq_integral_condMeanLast]
  -- The key is to combine the twoPointEntropyLast and entropy of condMeanLast correctly
  -- Algebraic manipulation
  have key : ∀ ε' : Fin n → Bool,
      (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
       f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2 =
      twoPointEntropyLast f ε' + condMeanLast f ε' * log (condMeanLast f ε') := by
    intro ε'
    unfold twoPointEntropyLast condMeanLast
    ring
  rw [show (fun ε' => (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
           f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2) =
      (fun ε' => twoPointEntropyLast f ε' + condMeanLast f ε' * log (condMeanLast f ε'))
    from funext key]
  rw [integral_add Integrable.of_finite Integrable.of_finite]
  ring
end BernoulliLSI
