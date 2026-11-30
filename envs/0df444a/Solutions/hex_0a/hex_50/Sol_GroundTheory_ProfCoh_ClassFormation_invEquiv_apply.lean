-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:02:42.949655+00:00
-- url     : https://prove2.me/submissions/45e7fad6-9e87-4b05-9049-31a290c89bf6

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.ClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
namespace GroundTheory.ProfCoh.ClassFormation
theorem _root_.solution (U : OpenSubgroup G) (x : H2Open C U) : F.invEquiv U x = F.inv U x :=
  rfl
end GroundTheory.ProfCoh.ClassFormation
