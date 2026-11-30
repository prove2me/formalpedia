-- Prove2me | Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
-- name    : GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:39.448739+00:00
-- url     : https://prove2.me/theorems/97cf25cf-cc36-5950-ab6a-e704e4d93317
-- title:
--   Group Cohomology
-- statement:
--   Definitions and structural lemmas for Group Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/GroupCohomology.lean

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_c1.hex_65.Def_GroundTheory_ProfiniteCohomology_ColimitDefs
import Definitions.hex_75.hex_13.Def_GroundTheory_TateCohomology_CupProduct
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
section Comparison
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
end Comparison
section Levels
variable (U : OpenNormalSubgroup G) {p q n : ℕ}
variable (A B : Rep.{u} k G) [IsDiscreteRep A] [IsDiscreteRep B]
end Levels
end GroundTheory.ProfCoh


