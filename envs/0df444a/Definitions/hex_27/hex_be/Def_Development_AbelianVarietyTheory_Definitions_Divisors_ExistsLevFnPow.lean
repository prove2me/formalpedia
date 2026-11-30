-- Prove2me | Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:27:31.46895+00:00
-- url     : https://prove2.me/theorems/27be04f1-8fbd-5ed4-8620-e1d4de663a4a
-- title:
--   Exists Lev Fn Pow
-- statement:
--   Definitions and structural lemmas for Exists Lev Fn Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsLevFnPow.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
namespace GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]
def embInt (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : integralClosure ℤ_[l] K →+* PadicAlgCl l :=
  K.val.toRingHom.comp (integralClosure ℤ_[l] K).val.toRingHom
end GlobalTheory.AdeleEv
end


