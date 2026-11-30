-- Prove2me | solution 1 for GlobalTheory.T.heckeChar_isUnitary_of_unitary_infinityType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:14.193288+00:00
-- url     : https://prove2.me/submissions/71109d16-9a5f-4b7c-81dd-94a3ebcf102d

import Mathlib
import Definitions.hex_05.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityType
import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharIsUnitaryOfUnitaryInfinityTypeStatement
import Theorems.hex_8a.hex_aa.Thm_GlobalTheory_HeckeUnitaryInf_isUnitary_of_hasInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (χ : Formalism.L2.Host.HChar L) {I : Type} [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ), χ.HasInf φ n → χ.IsUnitary := by
  first | exact @GlobalTheory.HeckeUnitaryInf.isUnitary_of_hasInf | exact GlobalTheory.HeckeUnitaryInf.isUnitary_of_hasInf | (intros; apply GlobalTheory.HeckeUnitaryInf.isUnitary_of_hasInf <;> assumption)
end _root_.GlobalTheory.T
