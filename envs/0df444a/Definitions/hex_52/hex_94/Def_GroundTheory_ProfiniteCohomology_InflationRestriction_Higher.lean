-- Prove2me | Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
-- name    : GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:32.856947+00:00
-- url     : https://prove2.me/theorems/5294d6be-1d73-5dd1-bf17-98b1e0b094fd
-- title:
--   Higher
-- statement:
--   Definitions and structural lemmas for Higher, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Theorems.hex_21.hex_4a.Thm_GroundTheory_ProfCoh_cohomologyInfl_comp_cohomologyRes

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
open CategoryTheory Limits
universe u
section Complex
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)
end Complex
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Invariants
variable {X : ShortComplex (Rep.{u} k G)} [IsDiscreteRep X.X₁] [IsDiscreteRep X.X₂]
  [IsDiscreteRep X.X₃]
end Invariants
section ShortComplex
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
@[simps X₁ X₂ X₃ f g]
noncomputable def infResShortComplex (n : ℕ) : ShortComplex (ModuleCat k) where
  X₁ := cohomology (A.quotientToInvariants N) (n + 1)
  X₂ := cohomology A (n + 1)
  X₃ := cohomology (Rep.res N.subtype A) (n + 1)
  f := cohomologyInfl A N (n + 1)
  g := cohomologyRes A N (n + 1)
  zero := cohomologyInfl_comp_cohomologyRes A N n
end ShortComplex
section Shift
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
instance isDiscreteRep_res_coindCokernel : IsDiscreteRep (Rep.res N.subtype (coindCokernel A)) :=
  isDiscreteRep_res_subtype _ N
variable [TotallyDisconnectedSpace G]
variable {A N}
end Shift
end GroundTheory.ProfCoh


