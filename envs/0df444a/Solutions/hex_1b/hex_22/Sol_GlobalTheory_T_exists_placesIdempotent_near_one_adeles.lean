-- Prove2me | solution 1 for GlobalTheory.T.exists_placesIdempotent_near_one_adeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:45:33.252527+00:00
-- url     : https://prove2.me/submissions/cd184607-b3b0-427e-82e7-1ecc3700120c

import Mathlib
import Definitions.hex_cf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlacesIdempotentNearOneAdeles
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlacesIdempotentNearOneAdelesStatement
import Theorems.hex_52.hex_77.Thm_GlobalTheory_placesIdem_tendsto_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], ∀ U : Set (AF F), U ∈ 𝓝 (1 : AF F) → ∃ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε ∧ ε ∈ U := by
  first | exact @GlobalTheory.placesIdem_tendsto_one | exact GlobalTheory.placesIdem_tendsto_one | (intros; apply GlobalTheory.placesIdem_tendsto_one <;> assumption)
end _root_.GlobalTheory.T
