-- Prove2me | Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
-- name    : GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:58.415161+00:00
-- url     : https://prove2.me/theorems/e4ccd83b-0811-4a3a-8204-1622abd6bee5
-- title:
--   PTorsion Equidistribution
-- statement:
--   Definitions and structural lemmas for PTorsion Equidistribution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
namespace TorsionEquidistribution
def gridPoint (n m : ℕ) (j : Fin n → ℤ) : Fin n → AddCircle (1 : ℝ) :=
  fun i => (((j i : ℝ) / m : ℝ) : AddCircle (1 : ℝ))
end TorsionEquidistribution
end
end GroundTheory.Heights₂.Heights


