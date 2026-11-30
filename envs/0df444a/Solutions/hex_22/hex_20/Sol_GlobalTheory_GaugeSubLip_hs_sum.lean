-- Prove2me | solution 1 for GlobalTheory.GaugeSubLip.hs_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:32:08.945987+00:00
-- url     : https://prove2.me/submissions/95e0bf12-73f0-4554-8786-31a1842019d8

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_00.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartAlmostIsometricNearOne
import Theorems.hex_65.hex_3e.Thm_GlobalTheory_GaugeSubLip_hs_eq
import Theorems.hex_71.hex_37.Thm_GlobalTheory_GaugeSubLip_trForm_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubLip
open Formalism.REAL GlobalTheory.GaugeSubLoc
variable {n d : ℕ}
namespace GlobalTheory.GaugeSubLip
theorem _root_.solution (E : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ i k, trForm n (E i) (E k) = if i = k then 1 else 0) (a : Fin d → ℝ) :
    hs (∑ i, a i • E i) = ∑ i, a i ^ 2 := by
  rw [hs_eq, map_sum (trForm n (∑ i, a i • E i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, trForm_sum E hE, smul_eq_mul, sq]
end GlobalTheory.GaugeSubLip
