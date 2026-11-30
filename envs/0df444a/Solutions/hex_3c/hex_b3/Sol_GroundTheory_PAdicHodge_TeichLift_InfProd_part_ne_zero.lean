-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.InfProd.part_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:34.773137+00:00
-- url     : https://prove2.me/submissions/0316454e-84ef-4ada-8cc3-fad2fd99e233

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_8f.hex_3a.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_one_le_norm_part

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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
open GroundTheory.PAdicHodge.TeichLift.InfProd
variable {T} (F : T.InfProd ρ0)
namespace GroundTheory.PAdicHodge.TeichLift.InfProd
theorem _root_.solution (n : ℕ) : F.part n ≠ 0 := by
  intro h
  have := F.one_le_norm_part n (topRad ρ0)
  rw [h, extNorm_zero] at this
  linarith
end GroundTheory.PAdicHodge.TeichLift.InfProd
