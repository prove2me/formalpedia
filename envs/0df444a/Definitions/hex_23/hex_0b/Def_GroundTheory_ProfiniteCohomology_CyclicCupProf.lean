-- Prove2me | Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
-- name    : GroundTheory_ProfiniteCohomology_CyclicCupProf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:56:59.532394+00:00
-- url     : https://prove2.me/theorems/230bd9d8-bf5c-59d0-8886-680c807a0b00
-- title:
--   Cyclic Cup Prof
-- statement:
--   Definitions and structural lemmas for Cyclic Cup Prof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupProf.lean

import Mathlib
import Definitions.hex_07.hex_7f.Def_GroundTheory_ProfiniteCohomology_CyclicCupGaloisDefs
import Definitions.hex_8a.hex_f9.Def_GroundTheory_ProfiniteCohomology_CyclicCupInflation
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
def charAdd {G : Type} [Group G] [TopologicalSpace G] (χ : Additive G →ₜ+ QZ) :
    Additive G →+ AddCircle (1 : ℚ) :=
  QZ.toAddCircle.toAddMonoidHom.comp χ.toAddMonoidHom
section Profinite
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
section Cocycles
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
end Cocycles
end Profinite
end GroundTheory.ProfCoh


