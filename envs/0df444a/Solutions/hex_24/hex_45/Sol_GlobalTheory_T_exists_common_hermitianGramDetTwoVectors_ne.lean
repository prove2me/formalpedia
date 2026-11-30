-- Prove2me | solution 1 for GlobalTheory.T.exists_common_hermitianGramDetTwoVectors_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:09.626686+00:00
-- url     : https://prove2.me/submissions/796188d2-557a-4f34-97c9-12834b7c8483

import Mathlib
import Definitions.hex_3b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNe
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_f5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNeStatement
import Theorems.hex_f0.hex_70.Thm_P2M_GlobalTheory_exists_common_hermitianGramDetTwoVectors_ne__7750e9b31464


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J → ∀ x y : Fin M → E, hE σ J x x ≠ 0 → hE σ J y y ≠ 0 → ∃ w : Fin M → E, gram2E σ J x w ≠ 0 ∧ gram2E σ J w y ≠ 0 := by
  first | exact @GlobalTheory.exists_common_hermitianGramDetTwoVectors_ne' | exact GlobalTheory.exists_common_hermitianGramDetTwoVectors_ne' | (intros; apply GlobalTheory.exists_common_hermitianGramDetTwoVectors_ne' <;> assumption)
end _root_.GlobalTheory.T
