-- Prove2me | solution 1 for ThreeSum.Scales.radix_log_tendsto_atTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:38:35.370341+00:00
-- url     : https://prove2.me/submissions/43f03129-7f85-4b6d-94a0-082dfd1fd332

import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_30.hex_25.Def_Submission_ThreeSum_Asymptotics
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
import Theorems.hex_25.hex_44.Thm_ThreeSum_Scales_radix_log_ratio_tendsto
import Theorems.hex_22.hex_59.Thm_ThreeSum_Asymptotics_log_nat_tendsto_atTop
import Theorems.hex_8a.hex_ef.Thm_ThreeSum_Parameters_E_bounds


set_option autoImplicit false
open ThreeSum ThreeSum.Scales
open Filter Real
open scoped Topology
noncomputable section
namespace ThreeSum.Scales
theorem _root_.solution :
    Tendsto (fun n : ℕ => Real.log (radix n : ℝ)) atTop atTop := by
  have hpositive : (0 : ℝ) < (Parameters.E + 1 / 2) / 5 := by
    have h := Parameters.E_bounds.1
    linarith
  have h := radix_log_ratio_tendsto.pos_mul_atTop hpositive
    Asymptotics.log_nat_tendsto_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact div_mul_cancel₀ _ hlog
end ThreeSum.Scales
