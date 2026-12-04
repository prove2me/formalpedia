-- Prove2me | Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
-- name    : GroundTheory_PAdicHodge_RobbaAmice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:38:13.673796+00:00
-- url     : https://prove2.me/theorems/ce579245-70cd-5f43-9f9b-b9468f3a3360
-- title:
--   Robba Amice
-- statement:
--   Definitions and structural lemmas for Robba Amice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAmice.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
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
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Robba
variable (K) in

def amiceSet : Set (ℤ → K) :=
  {a | BddAbove (Set.range fun n => ‖a n‖) ∧ Tendsto (fun n : ℕ => a (-(n : ℤ))) atTop (𝓝 0)}
def norm1 (f : Robba K) : ℝ := ⨆ n, ‖f.coeff n‖
end Robba
end GroundTheory.PAdicHodge


