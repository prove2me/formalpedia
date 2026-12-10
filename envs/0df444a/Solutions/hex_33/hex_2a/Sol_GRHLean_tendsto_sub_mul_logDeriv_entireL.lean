-- Prove2me | solution 1 for GRHLean.tendsto_sub_mul_logDeriv_entireL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T07:53:24.265818+00:00
-- url     : https://prove2.me/submissions/d462155c-544a-4926-a805-02b0d0aa1357

import Mathlib
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_37.hex_75.Def_GRHLeanT002
import Definitions.hex_64.hex_42.Def_GRHLeanT009
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377
import Theorems.hex_b9.hex_b8.Thm_GRHLean_LSeriesHasSum_mul_vonMangoldt
import Theorems.hex_b7.hex_c4.Thm_GRHLean_entireL_ne_zero
import Theorems.hex_a8.hex_86.Thm_GRHLean_exists_pos_le_norm_gaussianMellin
import Theorems.hex_ea.hex_19.Thm_GRHLean_gaussianMellin_differentiableOn_and_bdd
import Theorems.hex_d1.hex_98.Thm_GRHLean_gaussianMellin_eq
import Theorems.hex_91.hex_df.Thm_GRHLean_gaussianTheta_poisson_summation
import Theorems.hex_30.hex_f3.Thm_GRHLean_integrableOn_laplace_of_abs_le
import Theorems.hex_1b.hex_7c.Thm_GRHLean_isPolar_primeError
import Theorems.hex_2f.hex_16.Thm_GRHLean_lambdaClass_nonneg_and_abs_le
import Theorems.hex_e8.hex_21.Thm_GRHLean_mellin_differentiableOn_and_bounded
import Theorems.hex_d3.hex_e1.Thm_GRHLean_mellin_gaussianTheta
import Theorems.hex_f2.hex_52.Thm_GRHLean_mellin_gaussianTheta_char
import Theorems.hex_06.hex_32.Thm_GRHLean_norm_gaussianMonomial_le
import Theorems.hex_a0.hex_8b.Thm_GRHLean_norm_gaussianTheta_char_le
import Theorems.hex_ff.hex_c1.Thm_GRHLean_poisson_summation_gaussianMonomial
import Theorems.hex_31.hex_ea.Thm_GRHLean_summable_and_norm_gaussianTheta_le
import Theorems.hex_b5.hex_90.Thm_GRHLean_summable_taylor_of_removable
import Theorems.hex_64.hex_7e.Thm_GRHLean_two_mul_gaussianTheta

-- from GRHLean.Lib.Analytic.Landau.PolarLandau

section
-- module Lib.Analytic.Landau.PolarLandau
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

lemma tendsto_sub_mul_logDeriv_entireL : (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
  Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ)
  s + 0)) := have ⟨g, a, b, e⟩ := (analyticAt_entireL ..).analyticOrderAt_ne_top.1 (entireL_ne_zero
    χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;> simp +contextual (disch := fun_prop) [logDeriv,
      field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
  (a.deriv.div a b).continuousAt)) (by simp)))⟩

end GRHLean
end

alias solution := GRHLean.tendsto_sub_mul_logDeriv_entireL
