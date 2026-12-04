-- Prove2me | Definitions.hex_b7.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Vanishing
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Vanishing
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:51:59.094697+00:00
-- url     : https://prove2.me/theorems/b739eb4b-9040-5924-8f79-09ce92c5d346
-- title:
--   Vanishing
-- statement:
--   Definitions and structural lemmas for Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Vanishing.lean

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
section Local
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
end Local
section Sylow
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
theorem rootsOfUnityFixing_normal (n : ℕ) [NeZero n] :
    ((rootsOfUnityFixing K Ksep n : OpenSubgroup Gal(Ksep/K)) : Subgroup Gal(Ksep/K)).Normal := by
  constructor
  intro σ hσ τ
  refine Subgroup.mem_iInf.2 fun x => ?_
  have h1 := Subgroup.mem_iInf.1 hσ ((galRootsOfUnity.{0} K Ksep n).ρ τ⁻¹ x)
  change (galRootsOfUnity.{0} K Ksep n).ρ (τ * σ * τ⁻¹) x = x
  change (galRootsOfUnity.{0} K Ksep n).ρ σ ((galRootsOfUnity.{0} K Ksep n).ρ τ⁻¹ x) =
    (galRootsOfUnity.{0} K Ksep n).ρ τ⁻¹ x at h1
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1,
    Representation.self_inv_apply]
def rootsOfUnityFixingNormal (n : ℕ) [NeZero n] : OpenNormalSubgroup Gal(Ksep/K) :=
  { rootsOfUnityFixing K Ksep n with isNormal' := rootsOfUnityFixing_normal n }
variable (K Ksep) [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
end Sylow
end GroundTheory.ProfCoh


