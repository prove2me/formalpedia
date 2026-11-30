-- Prove2me | Definitions.hex_2a.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscChartLaplacian
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscChartLaplacian
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:27:34.898286+00:00
-- url     : https://prove2.me/theorems/2ac6321d-6d60-5772-9c1d-afcca2d2dd01
-- title:
--   Statements Osc Chart Laplacian
-- statement:
--   Definitions and structural lemmas for Statements Osc Chart Laplacian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsOscChartLaplacian.lean

import Mathlib
import Definitions.hex_a6.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_OscMuLineObjects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian MeasureTheory
namespace OscLine
def oscChartPot (x : ℂ) : ℝ :=
  Real.log (oscMuNorm (fun p => ![1, x] p.2))
end OscLine
def OscChartLaplacianNotIntegrable.Statement : Prop :=
  ∀ r : ℝ, 0 < r → ¬ IntegrableOn (fun x : ℂ => Δ OscLine.oscChartPot x) (Metric.ball (0 : ℂ) r)
end GroundTheory.Heights₂.Heights.LowerBoundFree


