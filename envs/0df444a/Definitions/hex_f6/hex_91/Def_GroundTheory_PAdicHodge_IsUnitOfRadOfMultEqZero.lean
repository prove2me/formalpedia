-- Prove2me | Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
-- name    : GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T18:35:05.914345+00:00
-- url     : https://prove2.me/theorems/f691213b-6e30-5696-b28f-28e593631de1
-- title:
--   Is Unit Of Rad Of Mult Eq Zero
-- statement:
--   Definitions and structural lemmas for Is Unit Of Rad Of Mult Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_32.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_mem_Econ
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ
import Theorems.hex_22.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_prim_le
import Theorems.hex_38.hex_78.Thm_GroundTheory_PAdicHodge_TeichLift_teich_mem_int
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
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
def vInv : T.int := ↑((T.isUnit_ξtail hξ).unit⁻¹)
def normU : Γ := T.teich (T.coeff (ξ : Γ) 0) * (T.vInv hξ : Γ)
theorem normU_mem_int : T.normU hξ ∈ T.int :=
  T.int.mul_mem (T.teich_mem_int (T.norm_coeff_prim_le hξ 0)) (T.vInv hξ).2
def normPt : T.B := 1 + algebraMap Γ T.B (T.normU hξ) * IsLocalization.Away.invSelf T.π
theorem algebraMap_int_mem_Econ {x : Γ} (hx : x ∈ T.int) (ρ : Set.Ioo (0 : ℝ) 1) :
    algebraMap Γ T.B x ∈ T.Econ ρ := by
  rw [mem_Econ, coeffB_algebraMap]
  exact T.convergesAt_of_mem_int hx ρ.2.1 ρ.2.2
theorem normPt_mem_Econ (ρ : Set.Ioo (0 : ℝ) 1) : T.normPt hξ ∈ T.Econ ρ :=
  (T.Econ ρ).add_mem (T.Econ ρ).one_mem
    ((T.Econ ρ).mul_mem (T.algebraMap_int_mem_Econ (T.normU_mem_int hξ) ρ) (T.invSelf_mem_Econ ρ))
def normPtExt (ρ0 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ0 :=
  ((⟨T.normPt hξ, T.normPt_mem_Econ hξ ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)
def normUnit (ρ0 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ0 :=
  ((⟨algebraMap Γ T.B (T.vInv hξ) * IsLocalization.Away.invSelf T.π,
    (T.Econ ρ0).mul_mem (T.algebraMap_int_mem_Econ (T.vInv hξ).2 ρ0) (T.invSelf_mem_Econ ρ0)⟩ :
      T.Econ ρ0) : T.RobbaExt ρ0)
def normUnitInv (ρ0 : Set.Ioo (0 : ℝ) 1) : T.RobbaExt ρ0 :=
  ((⟨algebraMap Γ T.B (T.ξtail ξ) * algebraMap Γ T.B T.π,
    (T.Econ ρ0).mul_mem (T.algebraMap_int_mem_Econ (T.ξtail ξ).2 ρ0) (T.algebraMap_π_mem_Econ ρ0)⟩ :
      T.Econ ρ0) : T.RobbaExt ρ0)
variable [CompleteSpace L]
end TeichLift
end GroundTheory.PAdicHodge


