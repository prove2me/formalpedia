-- Prove2me | Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:17.273566+00:00
-- url     : https://prove2.me/theorems/92aaee01-c583-5565-8a5b-54e4f2604532
-- title:
--   Regularization Glue C2 Explicit
-- statement:
--   Definitions and structural lemmas for Regularization Glue C2 Explicit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueC2Explicit.lean

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end General
section Chart
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Chart
end
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
noncomputable section
section Glue
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Glue
end
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
namespace GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
end GlobalTheory.CompanionTheory.Ar.Giv


