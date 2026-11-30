-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_red_vInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:34.269481+00:00
-- url     : https://prove2.me/submissions/0382c673-e546-4ca6-983f-11124c3143f6

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_92.hex_98.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : ‖T.red (T.vInv hξ : Γ)‖ = 1 := by
  have h1 := congrArg T.red (T.ξtail_mul_vInv hξ)
  rw [map_mul, map_one] at h1
  have hV := T.norm_red_le_one _ (T.ξtail ξ).2
  have hW := T.norm_red_le_one _ (T.vInv hξ).2
  have hprod := congrArg norm h1
  rw [norm_mul, norm_one] at hprod
  refine le_antisymm hW ?_
  nlinarith [norm_nonneg (T.red (T.ξtail ξ : Γ)), norm_nonneg (T.red (T.vInv hξ : Γ))]
end GroundTheory.PAdicHodge.TeichLift
