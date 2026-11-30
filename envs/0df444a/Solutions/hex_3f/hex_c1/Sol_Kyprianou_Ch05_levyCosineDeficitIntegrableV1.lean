-- Prove2me | solution 1 for Kyprianou.Ch05.levyCosineDeficitIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:19:51.676263+00:00
-- url     : https://prove2.me/submissions/63350ca7-940f-4da4-92ae-bb97f30b6825

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_52.hex_c8.Thm_ProbabilityTheory_levyCompensatedIntegrand_def
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Integrability of the cosine deficit under any Levy measure. -/
theorem solution
    (ν : Measure ℝ) (hν : IsLevyMeasure ν) (u : ℝ) :
    Integrable (fun z => 1 - Real.cos (u * z)) ν := by
  have hi := ProbabilityTheory.integrable_levyCompensatedIntegrand hν u
  have hr : Integrable (fun z => (ProbabilityTheory.levyCompensatedIntegrand u z).re) ν :=
    Complex.reCLM.integrable_comp hi
  apply hr.neg.congr
  filter_upwards with z
  change -(ProbabilityTheory.levyCompensatedIntegrand u z).re = 1 - Real.cos (u * z)
  rw [ProbabilityTheory.levyCompensatedIntegrand_def]
  by_cases hz : |z| < 1 <;>
    simp [hz, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, mul_comm]

