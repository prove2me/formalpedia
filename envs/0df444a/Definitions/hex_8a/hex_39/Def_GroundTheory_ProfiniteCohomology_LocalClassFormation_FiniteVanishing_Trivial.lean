-- Prove2me | Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:39:16.294437+00:00
-- url     : https://prove2.me/theorems/8a3969ae-7c9a-5279-bcc8-19dd56bf3ebe
-- title:
--   Trivial
-- statement:
--   Definitions and structural lemmas for Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Trivial.lean

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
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
section Fixing
variable (K Ksep : Type) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] (n : ℕ)
  [NeZero n]
def rootsOfUnityFixing : OpenSubgroup Gal(Ksep/K) where
  toSubgroup := ⨅ x : galRootsOfUnity.{0} K Ksep n, stabilizer (galRootsOfUnity.{0} K Ksep n).ρ x
  isOpen' := by
    have : Finite (galRootsOfUnity.{0} K Ksep n) :=
      inferInstanceAs (Finite (Additive (rootsOfUnity n Ksep)))
    change IsOpen (((⨅ x : galRootsOfUnity.{0} K Ksep n,
      stabilizer (galRootsOfUnity.{0} K Ksep n).ρ x : Subgroup Gal(Ksep/K))) : Set Gal(Ksep/K))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun x => isOpen_stabilizer _ x
end Fixing
section Trivial
attribute [local instance 2000] Rep.hV2
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
variable {n : ℕ} (hn : (n : K) ≠ 0)
end Trivial
end GroundTheory.ProfCoh


