-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindShift_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:05:31.570675+00:00
-- url     : https://prove2.me/submissions/b93dd966-4a6e-4310-af38-1a8924274cbc

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_96.hex_4e.Thm_GroundTheory_ProfCoh_coindShift_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] {H : OpenSubgroup G} {M : Rep.{u} k G} [hN : (H : Subgroup G).Normal]
  {s : G}
omit hN
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ) (f : coindRes H M) (x : G) :
    ((coindShift (H := H) (M := M) s ^ i) f).1 x = M.ρ (x * (s ^ i)⁻¹ * x⁻¹) (f.1 (x * s ^ i)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, coindShift_apply, ih, ← Module.End.mul_apply, ← map_mul]
    have h1 : x * s⁻¹ * x⁻¹ * (x * s * (s ^ i)⁻¹ * (x * s)⁻¹) = x * (s ^ (i + 1))⁻¹ * x⁻¹ := by
      rw [pow_succ']
      group
    have h2 : x * s * s ^ i = x * s ^ (i + 1) := by rw [pow_succ', mul_assoc]
    rw [h1, h2]
end GroundTheory.ProfCoh
