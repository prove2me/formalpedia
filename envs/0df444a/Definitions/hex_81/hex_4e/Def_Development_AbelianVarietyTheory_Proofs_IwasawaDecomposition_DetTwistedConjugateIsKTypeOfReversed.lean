-- Prove2me | Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:18.454432+00:00
-- url     : https://prove2.me/theorems/814ec279-d86f-49ca-8424-f5b3d8dc519a
-- title:
--   Det Twisted Conjugate Is KType Of Reversed
-- statement:
--   Definitions and structural lemmas for Det Twisted Conjugate Is KType Of Reversed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetTwistedConjugateIsKTypeOfReversed.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ConjTwist
variable {k : ℕ}
abbrev tor (θ : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)
def revMat (k : ℕ) : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => if Fin.rev a = b then 1 else 0
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
end GlobalTheory.ConjTwist


