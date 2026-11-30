-- Prove2me | Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
-- name    : GroundTheory_PAdicHodge_ExtRobbaPointDiv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T23:34:28.925062+00:00
-- url     : https://prove2.me/theorems/0ffff138-75bd-4f29-9253-88349c922225
-- title:
--   Ext Robba Point Div
-- statement:
--   Definitions and structural lemmas for Ext Robba Point Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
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
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
def bddB (U : Γ) (N : ℕ) : T.B := algebraMap Γ T.B U * IsLocalization.Away.invSelf T.π ^ N
theorem bddB_mul_pow (U : Γ) (N : ℕ) :
    T.bddB U N * algebraMap Γ T.B T.π ^ N = algebraMap Γ T.B U := by
  rw [bddB, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf T.π),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one]
theorem bddB_mem_Econ {U : Γ} (hU : T.IsBddElt U) (N : ℕ) (ρ : Set.Ioo (0 : ℝ) 1) :
    T.bddB U N ∈ T.Econ ρ := by
  rw [mem_Econ, T.coeffB_eq (T.bddB_mul_pow U N), convergesAt_shift_iff ρ.2.1]
  exact T.convergesAt_of_isBddElt hU ρ.2.1 ρ.2.2
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
theorem algebraMap_ξ_mem_Econ (ρ0 : Set.Ioo (0 : ℝ) 1) : algebraMap Γ T.B ξ ∈ T.Econ ρ0 := by
  rw [mem_Econ, coeffB_algebraMap]
  exact T.convergesAt_of_mem_int ξ.2 ρ0.2.1 ρ0.2.2
def ξExt (ξ : T.int) (ρ0 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ0 :=
  ((⟨algebraMap Γ T.B ξ, T.algebraMap_ξ_mem_Econ (ξ := ξ) ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)
variable (hr : T.ptRad ξ ≤ ρ0)
end TeichLift
end GroundTheory.PAdicHodge


