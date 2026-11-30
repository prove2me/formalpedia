-- Prove2me | Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:48.070136+00:00
-- url     : https://prove2.me/theorems/0c035d62-1c92-5256-9772-2562852de4e7
-- title:
--   PTors Avg Descends
-- statement:
--   Definitions and structural lemmas for PTors Avg Descends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PTorsAvgDescends.lean

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
namespace TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
def term (N m : ℕ) (F : P.Fn) (u v : Fin P.g → ℤ) (z : Fin P.g → ℂ) : ℂ :=
  (P.autL N u v ((m : ℂ) • z))⁻¹ * F (z + (m : ℂ)⁻¹ • P.latVec u v)
end TorsAvgDescends
open TorsAvgDescends RigSymForm
end
end GroundTheory.Heights₂.Heights.KeyFormula


