-- Prove2me | solution 1 for P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_g__eq_29e158ed6f80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:53.856663+00:00
-- url     : https://prove2.me/submissions/d735823e-6f4f-4bf4-9c37-8a5fa8e8dc37

import Mathlib
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Theorems.hex_67.hex_a7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_eisSum_eq_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
namespace GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
theorem _root_.solution (L : PeriodPair) : g₃ L.lattice.toAddSubgroup = L.g₃ := by
  rw [g₃, eisSum_eq_G L (by norm_num), PeriodPair.g₃]
end GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods
