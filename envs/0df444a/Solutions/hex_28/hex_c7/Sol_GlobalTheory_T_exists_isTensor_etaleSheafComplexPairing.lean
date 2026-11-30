-- Prove2me | solution 1 for GlobalTheory.T.exists_isTensor_etaleSheafComplexPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:02:22.289284+00:00
-- url     : https://prove2.me/submissions/acd5a86a-1449-40ef-801d-7faaa01412b5

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairing
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_EtC_tensor_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I J : Cx R), ∃ (K : Cx R) (τ : Pair I J K), τ.IsTensor := by
  first | (exact @GlobalTheory.EtC.tensor_exists) | (exact GlobalTheory.EtC.tensor_exists) | (intros; apply GlobalTheory.EtC.tensor_exists  <;> assumption)
end _root_.GlobalTheory.T
