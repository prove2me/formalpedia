-- Prove2me | solution 1 for GlobalTheory.T.etaleSheafOfRingFunctor_isFinitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:12:08.481484+00:00
-- url     : https://prove2.me/submissions/6cbe6d33-ff11-4056-8dfb-b940f0a5c120

import Mathlib
import Definitions.hex_5d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitary
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitaryStatement
import Theorems.hex_a3.hex_70.Thm_GlobalTheory_ofRings_finitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)), PreservesFilteredColimitsOfSize.{0, 0} M → Finitary (ofRings R M) := by
  first
  | exact @GlobalTheory.ofRings_finitary
  | exact GlobalTheory.ofRings_finitary
  | (intros; apply GlobalTheory.ofRings_finitary <;> assumption)
end _root_.GlobalTheory.T
