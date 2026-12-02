-- Prove2me | solution 1 for DeGiorgi.weak_harnack_decay_exp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:30.506251+00:00
-- url     : https://prove2.me/submissions/820ddfee-249d-4a15-8ef5-d2833a335975

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    0 ≤ weak_harnack_decay_exp d := by
  unfold weak_harnack_decay_exp
  have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
  have hnum_nonneg : 0 ≤ (d : ℝ) * moserChi d := by
    positivity
  exact div_nonneg hnum_nonneg (c_crossover'_pos (d := d)).le
end DeGiorgi
