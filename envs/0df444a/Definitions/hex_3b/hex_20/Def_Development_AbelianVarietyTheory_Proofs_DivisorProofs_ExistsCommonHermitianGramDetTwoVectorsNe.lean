-- Prove2me | Definitions.hex_3b.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:41.391076+00:00
-- url     : https://prove2.me/theorems/3b20ef84-0a0e-5456-b561-eaf8612d8b3b
-- title:
--   Exists Common Hermitian Gram Det Two Vectors Ne
-- statement:
--   Definitions and structural lemmas for Exists Common Hermitian Gram Det Two Vectors Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonHermitianGramDetTwoVectorsNe.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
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
noncomputable section
namespace GlobalTheory.GramVec
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {M : ℕ}
  {J : Matrix (Fin M) (Fin M) E}
noncomputable def gramPoly (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (z a b : Fin M → E) : Polynomial E :=
  Polynomial.C (hE σ J z z) * (Polynomial.C (hE σ J a a) + Polynomial.X * Polynomial.C (hE σ J a b + hE σ J b a)
      + Polynomial.X ^ 2 * Polynomial.C (hE σ J b b))
    - (Polynomial.C (hE σ J z a) + Polynomial.X * Polynomial.C (hE σ J z b))
      * (Polynomial.C (hE σ J a z) + Polynomial.X * Polynomial.C (hE σ J b z))
section CM
variable [NumberField F] [NumberField E]
end CM
end GlobalTheory.GramVec


