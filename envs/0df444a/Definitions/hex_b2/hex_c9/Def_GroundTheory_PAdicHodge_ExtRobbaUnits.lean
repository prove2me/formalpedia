-- Prove2me | Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
-- name    : GroundTheory_PAdicHodge_ExtRobbaUnits
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:25.290407+00:00
-- url     : https://prove2.me/theorems/b2c9b953-6cd8-5cff-b6f2-6a89d8e57568
-- title:
--   Ext Robba Units
-- statement:
--   Definitions and structural lemmas for Ext Robba Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ
import Theorems.hex_9b.hex_84.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_algebraMap___mem_Econ_e50aaa839a7f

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
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
def halfRad (ρ1 : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(ρ1 : ℝ) / 2, by have := ρ1.2.1; positivity, by linarith [ρ1.2.1, ρ1.2.2]⟩
theorem halfRad_le (ρ1 : Set.Ioo (0 : ℝ) 1) : ((halfRad ρ1 : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ1 := by
  show (ρ1 : ℝ) / 2 ≤ ρ1; linarith [ρ1.2.1]
variable [CompleteSpace L]
def πExt (ρ1 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ1 :=
  ((⟨algebraMap Γ T.B T.π, T.algebraMap_π_mem_Econ ρ1⟩ : T.Econ ρ1) : T.RobbaExt ρ1)
def πInvExt (ρ1 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ1 :=
  ((⟨IsLocalization.Away.invSelf T.π, T.invSelf_mem_Econ ρ1⟩ : T.Econ ρ1) : T.RobbaExt ρ1)
end TeichLift
end GroundTheory.PAdicHodge


