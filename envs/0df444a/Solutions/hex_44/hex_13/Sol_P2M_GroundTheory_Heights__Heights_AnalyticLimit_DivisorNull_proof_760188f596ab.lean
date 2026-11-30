-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:27.443701+00:00
-- url     : https://prove2.me/submissions/0eeb8b5f-95d8-4569-ae80-b894e0cb9feb

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Theorems.hex_06.hex_53.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_isAnalyticSubset_compl_Yo_fb7801aec820
import Theorems.hex_3c.hex_20.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_interior_compl_Yo_00d6a849d8f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace DivisorNull
theorem _root_.solution : DivisorNull.Statement :=
  fun _ R => ⟨DivisorNull.isAnalyticSubset_compl_Yo R, DivisorNull.interior_compl_Yo R⟩
end DivisorNull
end GroundTheory.Heights₂.Heights.AnalyticLimit
