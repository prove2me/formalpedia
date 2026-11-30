-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lintegral_gauss_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:52:35.995942+00:00
-- url     : https://prove2.me/submissions/bd0c2c44-f220-495d-b6e7-e16d62a47597

import Definitions.hex_6d.hex_31.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_GaussB
import Definitions.hex_ca.hex_4f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LintegralGaussTri
import Theorems.hex_fe.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_gaussD_tri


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
theorem _root_.solution :
    ∫⁻ t in triPos N, ENNReal.ofReal (Real.exp (-hs (upMat t))) * ENNReal.ofReal (qrWt t) =
      ENNReal.ofReal (Real.pi ^ (N * (N - 1) / 2) * (∏ i ∈ range N, (i.factorial : ℝ)) / 2 ^ N) :=
  gaussD_tri
end ReciprocityTheory.ChartRestriction.DS
