-- Prove2me | Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
-- name    : GroundTheory_ProfiniteCohomology_ClassFormations
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:38:48.520718+00:00
-- url     : https://prove2.me/theorems/737a44ce-ae3a-5bb4-b5c6-0956c2b51ff6
-- title:
--   Class Formations
-- statement:
--   Definitions and structural lemmas for Class Formations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations.lean

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section QuotQuot
variable {U V V' : Subgroup G} [(V.subgroupOf U).Normal] [(V'.subgroupOf U).Normal]
def quotQuotHom (h : V' ≤ V) : U ⧸ V'.subgroupOf U →* U ⧸ V.subgroupOf U :=
  QuotientGroup.map _ _ (MonoidHom.id U) fun _ hx => h hx
omit [IsTopologicalGroup G] in
theorem continuous_quotQuotHom (h : V' ≤ V) : Continuous (quotQuotHom (U := U) h) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk
variable (C : Rep.{u} k G)
noncomputable def quotQuotRepHom (h : V' ≤ V) :
    Rep.res (quotQuotHom (U := U) h)
        ((Rep.res U.subtype C).quotientToInvariants (V.subgroupOf U)) ⟶
      (Rep.res U.subtype C).quotientToInvariants (V'.subgroupOf U) :=
  Rep.ofHom
    { toFun := fun m => ⟨m.1, fun n => m.2 ⟨n.1, h n.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      isIntertwining' := fun x => by
        induction x using QuotientGroup.induction_on
        rfl }
variable [IsDiscreteRep C]
noncomputable def cohomologyInflQuotQuot (h : V' ≤ V) (n : ℕ) :
    cohomology ((Rep.res U.subtype C).quotientToInvariants (V.subgroupOf U)) n ⟶
      cohomology ((Rep.res U.subtype C).quotientToInvariants (V'.subgroupOf U)) n :=
  cohomologyMapAlong (quotQuotHom h) (continuous_quotQuotHom h) (quotQuotRepHom C h) n
end QuotQuot
namespace PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
end PreClassFormation
namespace ClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
end ClassFormation
namespace ClassFormationAt
variable [CompactSpace G] [TotallyDisconnectedSpace G] {P : Set Nat.Primes}
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormationAt P C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (hP : ∀ p : Nat.Primes, (p : ℕ) ∣ (V : Subgroup G).relIndex U → p ∈ P)
end ClassFormationAt
end GroundTheory.ProfCoh


