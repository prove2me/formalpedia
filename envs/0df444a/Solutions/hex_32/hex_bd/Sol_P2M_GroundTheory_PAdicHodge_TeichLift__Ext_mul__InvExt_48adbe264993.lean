-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:40:38.744414+00:00
-- url     : https://prove2.me/submissions/bad914fd-9121-4dea-89fc-14d1441695bd

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ρ1 : Set.Ioo (0 : ℝ) 1) : T.πExt ρ1 * T.πInvExt ρ1 = 1 := by
  rw [πExt, πInvExt, ← Completion.coe_mul, ← Completion.coe_one]
  congr 1
  exact Subtype.ext (IsLocalization.Away.mul_invSelf T.π)
end GroundTheory.PAdicHodge.TeichLift
