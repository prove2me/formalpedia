-- Prove2me | Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
-- name    : GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:28:36.07176+00:00
-- url     : https://prove2.me/theorems/139f08c2-ff2a-5b7d-9ce5-5751d36b7d61
-- title:
--   Cohomology Res Mem Cohomology Conj Invariants
-- statement:
--   Definitions and structural lemmas for Cohomology Res Mem Cohomology Conj Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Formulas
variable (A : Rep.{u} k G) [IsDiscreteRep A]
end Formulas
section Conj
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
theorem continuous_conjHom (g : G) : Continuous (GroundTheory.GroupCoh.conjHom N g) :=
  Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
noncomputable def cohomologyConj (n : ℕ) (g : G) :
    cohomology (Rep.res N.subtype A) n ⟶ cohomology (Rep.res N.subtype A) n :=
  cohomologyMapAlong (GroundTheory.GroupCoh.conjHom N g) (continuous_conjHom N g)
    (GroundTheory.GroupCoh.conjMor A N g) n
def cohomologyConjInvariants (n : ℕ) : Submodule k (cohomology (Rep.res N.subtype A) n) where
  carrier := {x | ∀ g : G, (cohomologyConj A N n g).hom x = x}
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero _
  smul_mem' r x hx g := by rw [map_smul, hx g]
noncomputable abbrev cocycleOneApply (z : cocycles (Rep.res N.subtype A) 1) (n : N) : A :=
  (((cochainsComplex (Rep.res N.subtype A)).iCycles 1).hom z).1 fun _ => n
noncomputable abbrev cocycleOneApplyG (y : cocycles A 1) (g : G) : A :=
  (((cochainsComplex A).iCycles 1).hom y).1 fun _ => g
end Conj
end GroundTheory.ProfCoh


