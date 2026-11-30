-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_exists_chart_mem_alt_6036689377df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:27.325227+00:00
-- url     : https://prove2.me/submissions/265068f0-181f-4689-a213-411b7bb90af6

import Mathlib
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull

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
theorem _root_.solution {A : FinHolAtlas D X} (R : RegChartData A) (x : X) :
    ∃ j, x ∈ (R.ψ j).source ∧ R.ψ j x ∈ R.W j := by
  obtain ⟨j, hx, hW⟩ := R.cover x
  exact ⟨j, hx, R.closure_W'_subset j (subset_closure (R.closure_W''_subset j (subset_closure hW)))⟩
end DivisorNull
end GroundTheory.Heights₂.Heights.AnalyticLimit
