-- Prove2me | solution 1 for DeGiorgi.exists_moserDyadicRadius_near
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:47.35068+00:00
-- url     : https://prove2.me/submissions/6b223fbd-2442-493a-9cd0-cbdafd8c77a2

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_58.hex_d7.Thm_DeGiorgi_moserDyadicRadius_eq_half_pow


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ (1 / 4 : ℝ)) :
    ∃ n : ℕ, moserDyadicRadius (n + 1) < δ ∧ δ ≤ moserDyadicRadius n := by
  have h4δ_pos : 0 < (4 : ℝ) * δ := by positivity
  have h4δ_le : (4 : ℝ) * δ ≤ 1 := by nlinarith
  rcases exists_nat_pow_near_of_lt_one h4δ_pos h4δ_le
      (by norm_num : 0 < (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn_lt, hn_le⟩
  refine ⟨n, ?_, ?_⟩
  · rw [moserDyadicRadius_eq_half_pow]
    nlinarith
  · rw [moserDyadicRadius_eq_half_pow]
    nlinarith
end DeGiorgi
