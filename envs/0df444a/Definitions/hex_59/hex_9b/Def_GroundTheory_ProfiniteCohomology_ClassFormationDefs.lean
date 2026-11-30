-- Prove2me | Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
-- name    : GroundTheory_ProfiniteCohomology_ClassFormationDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:51:09.679813+00:00
-- url     : https://prove2.me/theorems/599b3e6b-026e-4c59-976a-7af5ac52b504
-- title:
--   Class Formation Defs
-- statement:
--   Definitions and structural lemmas for Class Formation Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormationDefs.lean

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section ResLE
omit [IsTopologicalGroup G] in

theorem continuous_subgroup_inclusion {U V : Subgroup G} (h : V ≤ U) :
    Continuous (Subgroup.inclusion h) :=
  continuous_induced_rng.2 continuous_subtype_val
variable (A : Rep.{u} k G)
def resResHom {U V : Subgroup G} (h : V ≤ U) :
    Rep.res (Subgroup.inclusion h) (Rep.res U.subtype A) ⟶ Rep.res V.subtype A :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
variable [IsDiscreteRep A]
noncomputable def cohomologyResLE {U V : Subgroup G} (h : V ≤ U) (n : ℕ) :
    cohomology (Rep.res U.subtype A) n ⟶ cohomology (Rep.res V.subtype A) n :=
  cohomologyMapAlong (Subgroup.inclusion h) (continuous_subgroup_inclusion h) (resResHom A h) n
instance isDiscreteRep_res_quotientToInvariants (W : Subgroup G) (N : Subgroup W) [N.Normal] :
    IsDiscreteRep ((Rep.res W.subtype A).quotientToInvariants N) :=
  isDiscreteRep_quotientToInvariants_of_normal _ _
end ResLE
noncomputable abbrev H2Open (C : Rep.{u} k G) [IsDiscreteRep C] (U : OpenSubgroup G) : Type u :=
  cohomology (Rep.res (U : Subgroup G).subtype C) 2
structure PreClassFormation (C : Rep.{u} k G) [IsDiscreteRep C] where

  inv : ∀ U : OpenSubgroup G, H2Open C U →+ QZ

  isZero_H1_open_subgroups : ∀ U : OpenSubgroup G,
    Limits.IsZero (cohomology (Rep.res (U : Subgroup G).subtype C) 1)

  inv_res : ∀ (U V : OpenSubgroup G) (h : V ≤ U) (x : H2Open C U),
    inv V ((cohomologyResLE C (show (V : Subgroup G) ≤ U from h) 2).hom x) =
      (V : Subgroup G).relIndex U • inv U x
structure ClassFormation (C : Rep.{u} k G) [IsDiscreteRep C] extends PreClassFormation C where

  inv_bijective : ∀ U : OpenSubgroup G, Function.Bijective (inv U)
structure ClassFormationAt (P : Set Nat.Primes) (C : Rep.{u} k G) [IsDiscreteRep C]
    extends PreClassFormation C where

  inv_injective : ∀ U : OpenSubgroup G, Function.Injective (inv U)

  primaryComponent_le_range : ∀ (U : OpenSubgroup G), ∀ p ∈ P,
    ∀ x ∈ AddCommMonoid.primaryComponent QZ (p : ℕ), x ∈ (inv U).range
namespace PreClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
noncomputable abbrev H2Quotient (C : Rep.{u} k G) [IsDiscreteRep C] (U V : OpenSubgroup G)
    [((V : Subgroup G).subgroupOf U).Normal] : Type u :=
  cohomology ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
    ((V : Subgroup G).subgroupOf U)) 2
noncomputable def fundamentalClass (U V : OpenSubgroup G)
    [((V : Subgroup G).subgroupOf U).Normal] : H2Quotient C U V :=
  haveI : Nonempty (H2Quotient C U V) := ⟨0⟩
  Function.invFun
    (fun x : H2Quotient C U V =>
      F.inv U ((cohomologyInfl (Rep.res (U : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf U) 2).hom x))
    (QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ)))
end PreClassFormation
end GroundTheory.ProfCoh


