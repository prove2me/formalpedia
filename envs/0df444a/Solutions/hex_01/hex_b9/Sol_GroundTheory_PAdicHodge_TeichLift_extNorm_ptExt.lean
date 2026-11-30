-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_ptExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:46.685187+00:00
-- url     : https://prove2.me/submissions/84d2d29d-0924-4cb8-90ef-c9f75172958b

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_7b.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_prim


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
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 ρ (T.ξExt ξ ρ0) = max (T.ptRad ξ) ρ := by
  rw [ξExt, extNorm_coe]
  show gaussNorm (T.coeffB (algebraMap Γ T.B ξ)) ρ = _
  rw [coeffB_algebraMap, T.gaussNorm_prim hξ (rad_pos ρ0 ρ) (rad_lt_one ρ0 ρ)]
  rfl
end GroundTheory.PAdicHodge.TeichLift
