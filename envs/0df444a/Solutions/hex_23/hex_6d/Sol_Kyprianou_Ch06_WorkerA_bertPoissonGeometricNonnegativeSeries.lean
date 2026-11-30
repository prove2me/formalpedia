-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:21:41.037207+00:00
-- url     : https://prove2.me/submissions/4514143b-4479-4277-83f2-1ba40b20b53d

import Theorems.hex_2c.hex_d5.Thm_AvramDividend_Classical_chat06_poisson_count_pgf_general
import Theorems.hex_8a.hex_d7.Thm_AvramDividend_Classical_avram_a27_poisson_real_geometric_sequence_integrable_20261117
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Nonnegative geometric Poisson weights sum to the exponential generating function. -/
theorem solution (r : NNReal) (m : Real) (hm : 0 ≤ m) :
    (∑' n : Nat, poissonMeasure r {n} * (ENNReal.ofReal m)^n) =
      ENNReal.ofReal (Real.exp ((r : Real) * (m-1))) := by
  have hi := AvramDividend.Classical.avram_a27_poisson_real_geometric_sequence_integrable_20261117 r m
  have hn : 0 ≤ᵐ[poissonMeasure r] (fun n : Nat => m^n) :=
    Eventually.of_forall (fun n => pow_nonneg hm n)
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [AvramDividend.Classical.chat06_poisson_count_pgf_general] at he
  rw [lintegral_countable'] at he
  simpa only [ENNReal.ofReal_pow hm, mul_comm] using he.symm
