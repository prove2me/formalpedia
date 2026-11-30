-- Prove2me | Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:25:47.506132+00:00
-- url     : https://prove2.me/theorems/664267b8-d1a5-5cb6-8a26-8e840ba17c34
-- title:
--   Statements Laplacian Holo Comp
-- statement:
--   Definitions and structural lemmas for Statements Laplacian Holo Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StatementsLaplacianHoloComp.lean

import Mathlib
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
open InnerProductSpace Laplacian
def LaplacianHoloComp.Statement : Prop :=
  ∀ (φ : ℂ → ℝ) (T : ℂ → ℂ) (t : ℂ), ContDiffAt ℝ 2 φ (T t) → AnalyticAt ℂ T t →
    Δ (φ ∘ T) t = ‖deriv T t‖ ^ 2 * Δ φ (T t)
end GroundTheory.Heights₂.Heights.LowerBoundFree


