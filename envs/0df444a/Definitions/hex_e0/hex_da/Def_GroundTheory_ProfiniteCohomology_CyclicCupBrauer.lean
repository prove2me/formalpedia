-- Prove2me | Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
-- name    : GroundTheory_ProfiniteCohomology_CyclicCupBrauer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:12:22.717051+00:00
-- url     : https://prove2.me/theorems/e0da1a37-e768-504e-a8bd-cfa8ba827051
-- title:
--   Cyclic Cup Brauer
-- statement:
--   Definitions and structural lemmas for Cyclic Cup Brauer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Theorems.hex_6f.hex_d1.Thm_GroundTheory_ProfCoh_mem_charKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
section Generic
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
end Generic
def charKerOpen {G : Type} [Group G] [TopologicalSpace G] (χ : Additive G →ₜ+ QZ) :
    OpenNormalSubgroup G where
  toSubgroup := charKer (charAdd χ)
  isOpen' := by
    have e : (charKer (charAdd χ) : Set G) = (fun g : G => χ (Additive.ofMul g)) ⁻¹' {0} := by
      ext g
      exact mem_charKer
    change IsOpen (charKer (charAdd χ) : Set G)
    rw [e]
    exact (isOpen_discrete _).preimage (χ.continuous_toFun.comp continuous_ofMul)
  isNormal' := inferInstance
section Galois
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
end Galois
end GroundTheory.ProfCoh


