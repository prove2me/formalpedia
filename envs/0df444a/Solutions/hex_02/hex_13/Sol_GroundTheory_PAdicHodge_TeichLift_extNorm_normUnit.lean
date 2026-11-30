-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.extNorm_normUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:44.23956+00:00
-- url     : https://prove2.me/submissions/8a399a7c-2965-4605-aec3-1e555b21faa2

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_23.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_norm_red_vInv
import Theorems.hex_e9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_coeffB_invSelf
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ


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
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 ρ (T.normUnit hξ ρ0) = (ρ : ℝ)⁻¹ := by
  rw [normUnit, extNorm_coe]
  have hρ0 := rad_pos ρ0 ρ
  have hρ1 := rad_lt_one ρ0 ρ
  show gaussNorm (T.coeffB (algebraMap Γ T.B (T.vInv hξ) * IsLocalization.Away.invSelf T.π)) ρ = _
  rw [(T.convergesAt_coeffB_mul hρ0 hρ1
    (T.algebraMap_int_mem_Econ (T.vInv hξ).2 ⟨ρ, hρ0, hρ1⟩)
    (T.invSelf_mem_Econ ⟨ρ, hρ0, hρ1⟩)).2, coeffB_algebraMap,
    T.gaussNorm_eq_one_of_mem_int (T.vInv hξ).2 (T.norm_red_vInv hξ) hρ0 hρ1, one_mul,
    coeffB_invSelf, gaussNorm_pi_single _ _ hρ0, norm_one, one_mul, zpow_neg, zpow_one]
end GroundTheory.PAdicHodge.TeichLift
