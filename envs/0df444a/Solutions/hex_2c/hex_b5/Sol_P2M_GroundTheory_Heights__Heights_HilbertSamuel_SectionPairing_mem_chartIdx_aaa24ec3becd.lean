-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_mem_chartIdx_aaa24ec3becd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:21:50.872251+00:00
-- url     : https://prove2.me/submissions/937fcc26-bb6f-4428-948d-1a55dcc4d8f0

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
theorem _root_.solution (x : X) : x ∈ (A.chart (chartIdx A x)).source :=
  Classical.choose_spec (A.cover x)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPairing
