-- Prove2me | solution 1 for DeGiorgi.C_harnack_le_C_holder_Moser
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:47.216392+00:00
-- url     : https://prove2.me/submissions/24b786f6-49aa-40d2-a74c-8f340bdb994d

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_4d.hex_88.Thm_DeGiorgi_localMoserBase_nonneg
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
import Theorems.hex_77.hex_72.Thm_DeGiorgi_one_le_C_weakHarnack_of


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution :
    C_harnack d ≤ C_holder_Moser d := by
  unfold C_holder_Moser
  have hlocal_nonneg : 0 ≤ localMoserBase d := localMoserBase_nonneg (d := d)
  have htwo_nonneg : 0 ≤ C_Moser d * (2 : ℝ) ^ (d : ℝ) := by
    refine mul_nonneg ?_ ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
    · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  have hweak_nonneg : 0 ≤ C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) := by
    refine mul_nonneg ?_ ?_
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_weakHarnack_of (d := d))
    · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ d) _
  have hsum_nonneg :
      0 ≤
        |C_harnack d| + localMoserBase d + C_Moser d * (2 : ℝ) ^ (d : ℝ) +
          C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) + 8 := by
    nlinarith [abs_nonneg (C_harnack d), hlocal_nonneg, htwo_nonneg, hweak_nonneg]
  have hsum_ge_abs :
      |C_harnack d| ≤
        |C_harnack d| + localMoserBase d + C_Moser d * (2 : ℝ) ^ (d : ℝ) +
          C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) + 8 := by
    nlinarith [hlocal_nonneg, htwo_nonneg, hweak_nonneg]
  have hmul_ge :
      |C_harnack d| + localMoserBase d + C_Moser d * (2 : ℝ) ^ (d : ℝ) +
          C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) + 8 ≤
        256 *
          (|C_harnack d| + localMoserBase d + C_Moser d * (2 : ℝ) ^ (d : ℝ) +
            C_weakHarnack_of d * (d : ℝ) ^ (d : ℝ) + 8) := by
    nlinarith
  exact le_trans (le_abs_self _) (le_trans hsum_ge_abs hmul_ge)
end DeGiorgi
