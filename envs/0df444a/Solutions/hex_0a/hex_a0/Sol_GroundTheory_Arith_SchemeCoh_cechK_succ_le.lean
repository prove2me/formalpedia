-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.cechK_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:14.064918+00:00
-- url     : https://prove2.me/submissions/442980c1-187e-4aef-9d22-bf428af0e126

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions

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
theorem _root_.solution {ι : Type u} (𝔘 : ι → X.Opens) (p n : ℕ) :
    cechK I 𝔘 p (F := F) (n + 1) ≤ cechK I 𝔘 p n := by
  rintro _ ⟨z, rfl⟩
  refine ⟨cechH.linearMap 𝔘 A (idealPowSucc I F n) p z, ?_⟩
  have h := congrArg (fun f => f.hom) (show modulesAbMap (idealPowSucc I F n) ≫
      modulesAbMap (idealPowι I F n) = modulesAbMap (idealPowι I F (n + 1)) by
    rw [← modulesAbMap_comp, idealPowSucc_ι])
  change cechHMap 𝔘 (modulesAbMap (idealPowι I F n)).hom p
      (cechHMap 𝔘 (modulesAbMap (idealPowSucc I F n)).hom p z) =
    cechHMap 𝔘 (modulesAbMap (idealPowι I F (n + 1))).hom p z
  rw [← cechHMap_comp]
  exact congrArg (fun f => cechHMap 𝔘 f p z) h
end GroundTheory.Arith.SchemeCoh
