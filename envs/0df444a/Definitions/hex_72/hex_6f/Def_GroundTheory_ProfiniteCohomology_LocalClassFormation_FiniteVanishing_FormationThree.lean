-- Prove2me | Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:02:20.430772+00:00
-- url     : https://prove2.me/theorems/726f4fac-f8ba-58d0-ad38-f34d4b2b1e1d
-- title:
--   Formation Three
-- statement:
--   Definitions and structural lemmas for Formation Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep C] (F : ClassFormation C)
end GroundTheory.ProfCoh


