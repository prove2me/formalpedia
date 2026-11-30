-- Prove2me | Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:46:28.733421+00:00
-- url     : https://prove2.me/theorems/3672bb8b-3c53-4d4e-8039-b5c9fe4edc4e
-- title:
--   PUnipotent Coordinates
-- statement:
--   Definitions and structural lemmas for PUnipotent Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PUnipotentCoordinates.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section
def leadCols {N : ℕ} (m l : Fin N) (j : Fin (l.val + 1)) : Fin N :=
  if hj : j.val < l.val then ⟨j.val, lt_trans hj l.isLt⟩ else m
end
end GroundTheory.Heights₂.Heights.FlagBundles


