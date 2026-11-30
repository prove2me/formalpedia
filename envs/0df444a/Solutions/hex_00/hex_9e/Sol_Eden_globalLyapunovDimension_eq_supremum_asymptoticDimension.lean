-- Prove2me | solution 1 for Eden.globalLyapunovDimension_eq_supremum_asymptoticDimension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:53:08.528866+00:00
-- url     : https://prove2.me/submissions/60c822ad-0a7d-41fc-bc38-964aada949f1

import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
import Theorems.hex_20.hex_a6.Thm_Eden_supremum_asymptoticDimension_attractor
import Theorems.hex_1c.hex_1b.Thm_Eden_globalLyapunovDimension_attractor


set_option autoImplicit true
noncomputable section
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) :
    globalLyapunovDimension c attractor = sSup (asymptoticDimension c '' attractor) := by
  rw [globalLyapunovDimension_attractor hc, supremum_asymptoticDimension_attractor hc]
  rfl
end Eden
