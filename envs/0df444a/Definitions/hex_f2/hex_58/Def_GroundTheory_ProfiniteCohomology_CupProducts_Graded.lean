-- Prove2me | Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
-- name    : GroundTheory_ProfiniteCohomology_CupProducts_Graded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:07:57.253899+00:00
-- url     : https://prove2.me/theorems/f258f869-8aa7-576e-b918-f19457957ba3
-- title:
--   Graded
-- statement:
--   Definitions and structural lemmas for Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Graded.lean

import Mathlib
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Invariants
variable (N : Subgroup G) [N.Normal]
def invariantsMap {A A' : Rep.{u} k G} (f : A ⟶ A') :
    A.quotientToInvariants N ⟶ A'.quotientToInvariants N :=
  (Rep.quotientToInvariantsFunctor k N).map f
end Invariants
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
end GroundTheory.ProfCoh


