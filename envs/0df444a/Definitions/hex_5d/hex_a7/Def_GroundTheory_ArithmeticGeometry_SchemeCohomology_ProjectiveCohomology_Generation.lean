-- Prove2me | Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:56.254892+00:00
-- url     : https://prove2.me/theorems/5da73874-2360-4df7-9d55-d28037e8014f
-- title:
--   Generation
-- statement:
--   Definitions and structural lemmas for Generation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Generation.lean

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
def globalSection (F : X.Modules) (m : Γ(F, ⊤)) : F.sections :=
  PresheafOfModules.sectionsMk (fun U => resF F (le_top : U.unop ≤ ⊤) m) (by
    intro U V f
    change (F.presheaf.map f) ((F.presheaf.map (homOfLE le_top).op) m) =
      (F.presheaf.map (homOfLE le_top).op) m
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    rfl)
end
end GroundTheory.Arith.SchemeCoh


