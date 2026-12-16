-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Params.primes_card_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:22:39.012135+00:00
-- url     : https://prove2.me/submissions/07760176-9808-4e74-aa7c-fc6b5f688002

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_fe.hex_2e.Thm_OAI_NumberTheory_ABC_Effective_Params_H_pos_q842
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_98.hex_c5.Thm_OAI_NumberTheory_ABC_Effective_Params_one_le_X_q842
import Theorems.hex_26.hex_f7.Thm_OAI_NumberTheory_ABC_Effective_Params_s_le_k_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Params
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective

open Real

namespace Params

variable (P : Params)

/-! ## Positivity -/

/-! ## Master scale for assembly -/

/-! ## Auxiliary primes -/

lemma mem_primes {p : ℕ} :
    p ∈ P.primes ↔ (P.H ^ 50 ≤ p ∧ (p : ℝ) ≤ P.H ^ 100) ∧ p.Prime := by
  rw [primes_def, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (pow_nonneg P.H_pos_q842.le _)]

/-! ## Labels -/

end Params
end OAI.NumberTheory.ABC.Effective
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Bounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A few convenient parameter bounds
-/

section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma X_le_H : P.X ≤ P.H :=
  P.H_eq.symm ▸ le_self_pow₀ P.one_le_X_q842 (by decide)

lemma one_le_H : 1 ≤ P.H := P.one_le_X_q842.trans P.X_le_H

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Primes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Supply of auxiliary primes

Adapted from the argument at the end of §9 (conclusion of
one-target criterion); use Mathlib's elementary Chebyshev bound.
-/

namespace OAI.NumberTheory.ABC.Effective.Params

open Real

private lemma primes_up_to (x : ℝ) (h : 10000 ≤ x) :
    3 * x ^ 90 ≤ (Nat.primeCounting ⌊x ^ 100⌋₊ : ℝ) := by
  have hx : 1 ≤ x := le_trans (by norm_num) h
  have h100 : 1 < x ^ 100 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h) (by decide)
  apply le_trans _ (Chebyshev.pi_ge' h100)
  rw [le_div_iff₀ (log_pos h100), log_pow, Nat.cast_ofNat]
  have hl := log_le_self (show 0 ≤ x from by linarith)
  have h1 : 3 * x ^ 90 * (100 * log x) ≤ 300 * x ^ 91 := by
    rw [show 300 * x ^ 91 = 3 * x ^ 90 * (100 * x) by ring]
    gcongr
  have h2 : log (x ^ 100 + 2) ≤ 3 + 100 * x := by
    calc
      _ ≤ log (3 * x ^ 100) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_self (show (0 : ℝ) ≤ 3 from by norm_num)]
  have h3 : (1/2 : ℝ) ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 from by norm_num)]
  have h4 : 10000 * x ^ 91 ≤ x ^ 100 := by
    rw [show x ^ 100 = x ^ 9 * x ^ 91 by ring]
    exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hx (by decide))) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h100.le),
    show x ≤ x ^ 91 from le_self_pow₀ hx (by decide)]

/-- There are enough primes in the interval. -/
theorem primes_card_q842_oai (P : Params) : P.H ^ 90 ≤ (P.primes.card : ℝ) := by
  have hsub : Nat.primesLE ⌊P.H ^ 100⌋₊ ⊆ Finset.range ⌈P.H ^ 50⌉₊ ∪ P.primes := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_range]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact P.mem_primes.mpr ⟨⟨Nat.ceil_le.mp (not_lt.mp h),
      (Nat.le_floor_iff (pow_nonneg P.H_pos_q842.le _)).mp hle⟩, hpr⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hc
  replace hc := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc
  have h : 10000 ≤ P.H :=
    (((le_trans (by norm_num) P.s_lo).trans P.s_le_k_q842).trans P.k_le_X_q842).trans P.X_le_H
  linarith [primes_up_to P.H h,
    Nat.ceil_lt_add_one (pow_nonneg P.H_pos_q842.le 50),
    pow_le_pow_right₀ P.one_le_H (by decide : 50 ≤ 90),
    one_le_pow₀ (n := 90) P.one_le_H]

end OAI.NumberTheory.ABC.Effective.Params
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Params.primes_card_q842_oai := @OAI.NumberTheory.ABC.Effective.Params.primes_card_q842_oai
