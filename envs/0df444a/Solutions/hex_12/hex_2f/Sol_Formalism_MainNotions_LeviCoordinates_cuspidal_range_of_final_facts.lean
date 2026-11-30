-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cuspidal_range_of_final_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:34.322663+00:00
-- url     : https://prove2.me/submissions/8f5da8a7-b093-496d-bd9d-73e305659a24

import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
import Theorems.hex_cc.hex_f2.Thm_Formalism_MainNotions_LeviCoordinates_cu_core_of_last
import Theorems.hex_ec.hex_55.Thm_Formalism_MainNotions_LeviCoordinates_cuspidal_range_of_reduced_facts
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A C : ℝ} (hn₀ : 1 ≤ n₀)
    (hC : 46 ≤ C) (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower) (h2 : X.GapAboveSquareRootThreshold C) (hE : X.LowProj) (hF : cu.FinStep X)
    (hS : cu.Last X) : X.CuspStep :=
  cuspidal_range_of_reduced_facts X D hdec hn₀ hC hX h1 h2 hE hF (cu_core_of_last X hn₀ hX hS)
end Formalism.MainNotions.LeviCoordinates
