-- Prove2me | Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
-- name    : GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:38:22.927358+00:00
-- url     : https://prove2.me/theorems/a685a7ce-2dc2-5b65-858c-844ff8c95e0d
-- title:
--   Ext Robba Trivial Units
-- statement:
--   Definitions and structural lemmas for Ext Robba Trivial Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialUnits.lean

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff
import Theorems.hex_ab.hex_a8.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_iff
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_mul__InvExt_48adbe264993
import Theorems.hex_d3.hex_03.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b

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
namespace GroundTheory.PAdicHodge
open Module PhiModule
namespace PhiModule.UnitOrd
variable {R : Type*} [CommRing R] {φ : R →+* R} (v : UnitOrd R φ)
end PhiModule.UnitOrd
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
  [CompleteSpace L]
theorem πTilde_ne_zero : T.πTilde ≠ 0 := by
  intro h
  have := T.ofRad_πExt ⟨1 / 2, by norm_num, by norm_num⟩
  rw [h] at this
  have h1 := T.πExt_mul_πInvExt ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := congrArg (T.ofRad ⟨1 / 2, by norm_num, by norm_num⟩) h1
  rw [map_mul, this, zero_mul, map_one] at h2
  exact zero_ne_one h2
theorem isUnit_πTilde : IsUnit T.πTilde := by
  rw [T.isUnit_iff]
  exact ⟨πTilde_ne_zero, ⟨TeichFrob.πEdag T, rfl⟩⟩
variable (T) in

def πUnit : T.RobbaTildeˣ := (isUnit_πTilde (T := T)).unit
namespace TeichFrob
variable (F : T.TeichFrob)
variable [IsAlgClosed L]
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


