-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.norm_dvd_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:00:10.323169+00:00
-- url     : https://prove2.me/submissions/30e99c65-83ad-44ed-8954-92afb00a0def

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Tactic
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution {x y : PhiInt} (h : x ∣ y) : norm x ∣ norm y := by
  rcases h with ⟨c, hc⟩
  exact ⟨norm c, by rw [hc, norm_mul]⟩
end QseriesFormalization.Ch10.PhiInt
