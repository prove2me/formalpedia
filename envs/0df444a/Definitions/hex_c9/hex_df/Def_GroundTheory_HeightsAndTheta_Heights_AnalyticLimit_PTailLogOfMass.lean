-- Prove2me | Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:14:16.554274+00:00
-- url     : https://prove2.me/theorems/c9df3bc0-c430-46b3-8806-4f45221d1ae8
-- title:
--   PTail Log Of Mass
-- statement:
--   Definitions and structural lemmas for PTail Log Of Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
namespace TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}
end TailLogOfMass
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


