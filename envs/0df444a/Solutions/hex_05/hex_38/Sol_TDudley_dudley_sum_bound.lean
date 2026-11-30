-- Prove2me | solution 1 for TDudley.dudley_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:40.500664+00:00
-- url     : https://prove2.me/submissions/4dfaeb7c-5213-468e-8595-38102593c7e0

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_d8.hex_2e.Thm_TDudley_dudley_analytical_sum_bound

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {f : ℝ → ℝ}
  {D : ℝ} (hD : 0 < D)
  (hf_antitone : AntitoneOn f (Set.Icc 0 D))
  (L : ℕ) (hL : 1 ≤ L) :
  ∑ k ∈ Finset.range (L - 1), 4 * (D * 2 ^ (-(k + 1 : ℝ))) * f (D * 2 ^ (-(k + 2 : ℝ))) ≤
  16 * ∫ x in Set.Icc (D * 2 ^ (-(L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)), f x := by
    convert dudley_analytical_sum_bound _ _ _ using 1 <;> norm_num [ mul_assoc, mul_comm, mul_left_comm ];
    rotate_left;
    rotate_left;
    use fun x => f ( x / 2 );
    exact D;
    any_goals exact L - 1;
    · exact hD;
    · exact fun x hx y hy hxy => hf_antitone ⟨ by linarith [ hx.1 ], by linarith [ hx.2 ] ⟩ ⟨ by linarith [ hy.1 ], by linarith [ hy.2 ] ⟩ ( by linarith );
    · norm_num [ Real.rpow_add, Real.rpow_neg ] ; ring_nf;
    · rw [ MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc ] ; rw [ ← intervalIntegral.integral_of_le, ← intervalIntegral.integral_of_le ] <;> norm_num [ Real.rpow_add, Real.rpow_neg ] <;> ring_nf <;> norm_num [ hD.le ] ;
      · cases L <;> norm_num [ pow_succ' ] at * ; ring_nf at *;
      · exact mul_le_of_le_one_right hD.le ( pow_le_one₀ ( by norm_num ) ( by norm_num ) );
      · nlinarith [ pow_le_pow_of_le_one ( by norm_num : ( 0 : ℝ ) ≤ 1 / 2 ) ( by norm_num ) hL ]
end TDudley
