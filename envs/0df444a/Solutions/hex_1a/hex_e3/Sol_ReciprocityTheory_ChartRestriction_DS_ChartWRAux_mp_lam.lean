-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ChartWRAux.mp_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:10.769382+00:00
-- url     : https://prove2.me/submissions/29f89ef2-0371-4e3e-acf1-6c8461afe4f1

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
import Theorems.hex_90.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_mp_rho
import Theorems.hex_a2.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_mp_sh
import Theorems.hex_f5.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_lam_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo
namespace ReciprocityTheory.ChartRestriction.DS.ChartWRAux
theorem _root_.solution : MeasurePreserving (lam (N := N)) volume volume := by
  rw [lam_eq]; exact mp_rho.comp mp_sh
end ReciprocityTheory.ChartRestriction.DS.ChartWRAux
