-- Prove2me | solution 1 for GlobalTheory.T.locallyConstant_spec_localRing_const_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:30:34.611447+00:00
-- url     : https://prove2.me/submissions/17b3e2fc-24ef-4063-831c-e598067b2b38

import Mathlib
import Definitions.hex_3b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSpecLocalRingConstBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSpecLocalRingConstBijectiveStatement
import Theorems.hex_75.hex_26.Thm_GlobalTheory_locallyConstant_spec_local_bijective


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
theorem _root_.solution : ∀ (R : Type) (A : Type) [CommRing A] [IsLocalRing A], Function.Bijective (fun c : R => LocallyConstant.const (Spec (CommRingCat.of A)) c) := by
  first | (exact @GlobalTheory.locallyConstant_spec_local_bijective) | (exact GlobalTheory.locallyConstant_spec_local_bijective) | (intros; apply GlobalTheory.locallyConstant_spec_local_bijective  <;> assumption)
end _root_.GlobalTheory.T
