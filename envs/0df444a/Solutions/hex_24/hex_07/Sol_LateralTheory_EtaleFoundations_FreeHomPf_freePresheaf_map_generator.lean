-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.FreeHomPf.freePresheaf_map_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:22.808986+00:00
-- url     : https://prove2.me/submissions/ac7bc30e-2b96-4d4a-84de-dac5ecc4d124

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_28.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafUniversalProperty
import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FreeHomPf
variable (R : Type) [CommRing R]
namespace LateralTheory.EtaleFoundations.FreeHomPf
theorem _root_.solution {P Q : PSh} (f : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((freeP R).map f).app (op U)).hom (ModuleCat.freeMk (ULift.up x) : ((freeP R).obj P).obj (op U)) =
      (ModuleCat.freeMk (ULift.up (f.app (op U) x)) : ((freeP R).obj Q).obj (op U)) :=
  ModuleCat.free_map_apply _ _
end LateralTheory.EtaleFoundations.FreeHomPf
