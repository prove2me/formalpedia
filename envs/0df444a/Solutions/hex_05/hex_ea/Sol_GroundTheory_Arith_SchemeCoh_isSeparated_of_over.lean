-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isSeparated_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:12:59.22728+00:00
-- url     : https://prove2.me/submissions/ec10e78e-944d-4a3e-a3b1-95737249825b

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [IsSeparated (X ↘ Spec (.of A))] : X.IsSeparated := by
  refine ⟨?_⟩
  rw [show terminal.from X = (X ↘ Spec (.of A)) ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance
end GroundTheory.Arith.SchemeCoh
