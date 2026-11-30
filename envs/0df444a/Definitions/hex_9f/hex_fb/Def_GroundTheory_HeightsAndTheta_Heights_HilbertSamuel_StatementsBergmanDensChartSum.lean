-- Prove2me | Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:09.329707+00:00
-- url     : https://prove2.me/theorems/9ffb6933-7ea7-54db-8c00-23234fa31c98
-- title:
--   Statements Bergman Dens Chart Sum
-- statement:
--   Definitions and structural lemmas for Statements Bergman Dens Chart Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBergmanDensChartSum.lean

import Mathlib
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
def BergmanDensChartSum.Statement : Prop :=
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (A : FinHolAtlas D X) (L : HolLineBundle A) (W : Weight L) (dV : SmoothVolume A)
    (P : ChartPartition A) (g : X → ℝ), Continuous g →
      ∫ x, g x * bergmanDens W dV x ∂dV.μ =
        (∑ j, ∫ y in (A.chart j).target,
          P.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) * chernTopDens W j y) / (D.factorial : ℝ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


