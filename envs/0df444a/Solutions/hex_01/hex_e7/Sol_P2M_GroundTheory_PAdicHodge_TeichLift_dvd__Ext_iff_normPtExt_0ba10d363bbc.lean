-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:45.307645+00:00
-- url     : https://prove2.me/submissions/11ff5d77-f50c-4258-98e4-0a77f31b3b03

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Theorems.hex_ce.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_normPtExt_eq
import Theorems.hex_4a.hex_e3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d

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
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} (x : T.RobbaExt ρ0) :
    T.ξExt ξ ρ0 ∣ x ↔ T.normPtExt hξ ρ0 ∣ x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨T.normUnitInv (ξ := ξ) ρ0 * y, by rw [ξExt_eq_normPtExt, mul_assoc]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨T.normUnit hξ ρ0 * y, by rw [normPtExt_eq, mul_assoc]⟩
end GroundTheory.PAdicHodge.TeichLift
