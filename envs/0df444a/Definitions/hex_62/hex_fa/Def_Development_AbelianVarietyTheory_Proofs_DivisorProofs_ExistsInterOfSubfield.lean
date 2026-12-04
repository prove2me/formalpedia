-- Prove2me | Definitions.hex_62.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInterOfSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInterOfSubfield
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:19:00.806148+00:00
-- url     : https://prove2.me/theorems/62faa0d2-7a08-591a-8c70-bbb44e514254
-- title:
--   Exists Inter Of Subfield
-- statement:
--   Definitions and structural lemmas for Exists Inter Of Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInterOfSubfield.lean

import Mathlib
import Definitions.hex_f1.hex_87.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExVal
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
namespace GlobalTheory.HeckeLocVals
def embField (E : Type) [Field E] [NumberField E] : IntermediateField ℚ ℂ :=
  ⨆ ψ : E →+* ℂ, ψ.toRatAlgHom.fieldRange
variable {E : Type} [Field E] [NumberField E]
instance embField_fd : FiniteDimensional ℚ (embField E) := by
  haveI : ∀ ψ : E →+* ℂ, FiniteDimensional ℚ ψ.toRatAlgHom.fieldRange := fun ψ =>
    ψ.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  exact IntermediateField.finiteDimensional_iSup_of_finite
end GlobalTheory.HeckeLocVals
namespace GlobalTheory.HeckeLocVals
variable {E : Type} [Field E] [NumberField E]
def rootsField (n : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z : ℂ | z ^ n = 1}
end GlobalTheory.HeckeLocVals


