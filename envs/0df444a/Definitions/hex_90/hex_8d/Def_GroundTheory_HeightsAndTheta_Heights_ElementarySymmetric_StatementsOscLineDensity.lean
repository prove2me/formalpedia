-- Prove2me | Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:36:42.267555+00:00
-- url     : https://prove2.me/theorems/908d5309-44e8-59e6-bd15-0917ea517164
-- title:
--   Statements Osc Line Density
-- statement:
--   Definitions and structural lemmas for Statements Osc Line Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsOscLineDensity.lean

import Mathlib
import Definitions.hex_2a.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscChartLaplacian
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
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo
def OscLineDensity.Statement : Prop :=
  ∀ (A B : Fin 2 → ℂ) (y : Fin 1 → ℂ), A 0 * B 1 - A 1 * B 0 ≠ 0 → A 0 + B 0 * y 0 ≠ 0 →
    A 1 + B 1 * y 0 ≠ 0 →
    maDensity (fun _ y' => Real.log (OscLine.oscMuNorm (fun p => A p.2 + B p.2 * y' 0))) y =
      ‖A 0 * B 1 - A 1 * B 0‖ ^ 2 / (2 * Real.pi * ‖A 0 + B 0 * y 0‖ ^ 4) *
        Δ OscLine.oscChartPot ((A 1 + B 1 * y 0) / (A 0 + B 0 * y 0))
end GroundTheory.Heights₂.Heights.LowerBoundFree


