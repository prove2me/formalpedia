-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hs_unitary_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:13.328625+00:00
-- url     : https://prove2.me/submissions/7d670065-fe1e-4d71-a481-52db55f89d2e

import Definitions.hex_6d.hex_31.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_GaussB
import Definitions.hex_ca.hex_4f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LintegralGaussTri
import Theorems.hex_4b.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_gaussB_hs_unitary_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k : UNgrp N) (M : Matrix (Fin N) (Fin N) ℂ) : hs (toM k * M) = hs M :=
  gaussB_hs_unitary_mul k M
end ReciprocityTheory.ChartRestriction.DS
