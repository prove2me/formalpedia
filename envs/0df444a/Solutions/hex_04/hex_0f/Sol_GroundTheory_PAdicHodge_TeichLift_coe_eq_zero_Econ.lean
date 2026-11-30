-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coe_eq_zero_Econ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:41.640668+00:00
-- url     : https://prove2.me/submissions/18389687-c557-405b-82a0-67af74b597a7

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_a0.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_eq_zero_of_mul_pow
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ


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
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {b : T.Econ ρ0} (hb : (b : T.RobbaExt ρ0) = 0) : b = 0 := by
  have h1 : T.extNorm ρ0 (topRad ρ0) (b : T.RobbaExt ρ0) = 0 := by rw [hb, extNorm_zero]
  rw [extNorm_coe] at h1
  change gaussNorm (T.coeffB b) (ρ0 : ℝ) = 0 at h1

  by_contra hb0
  have hb0' : (b : T.B) ≠ 0 := fun h => hb0 (Subtype.ext h)
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj T.π (b : T.B)
  have hx0 : x ≠ 0 := by
    rintro rfl; exact hb0' (T.eq_zero_of_mul_pow (by rw [hx, map_zero]))
  have hc := b.2
  rw [mem_Econ, T.coeffB_eq hx] at hc
  rw [T.coeffB_eq hx, gaussNorm_shift ρ0.2.1] at h1
  have hx0' : T.zcoeff x ≠ 0 := fun h => hx0 ((T.zcoeff_eq_zero_iff x).1 h)
  have := gaussNorm_pos ρ0.2.1 ((convergesAt_shift_iff ρ0.2.1 _).1 hc) hx0'
  have hz := zpow_pos ρ0.2.1 (-(n : ℤ))
  nlinarith [mul_pos this hz]
end GroundTheory.PAdicHodge.TeichLift
