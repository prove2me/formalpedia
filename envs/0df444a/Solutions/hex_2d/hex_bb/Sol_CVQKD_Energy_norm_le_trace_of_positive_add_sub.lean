-- Prove2me | solution 1 for CVQKD.Energy.norm_le_trace_of_positive_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:53.359899+00:00
-- url     : https://prove2.me/submissions/fac1afe2-acfc-4676-8b26-887e7cab063a

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

/-! A Hermitian cross-term estimate from positive real polarization. It uses
the established positive-decomposition trace norm, with no non-Hermitian norm
or purification assumption. The scalar optimization includes zero masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution {D T : HermitianTC G}
    (hp : Positive (D + T)) (hm : Positive (D - T)) : ‖T‖ ≤ realTrace D := by
  have h := traceNorm_le_decomposition
    (hp.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (hm.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by module : T = (1 / 2 : ℝ) • (D + T) - (1 / 2 : ℝ) • (D - T))
  change ‖T‖ ≤ _ at h
  simp only [map_smul, map_add, map_sub, smul_eq_mul] at h
  linarith
