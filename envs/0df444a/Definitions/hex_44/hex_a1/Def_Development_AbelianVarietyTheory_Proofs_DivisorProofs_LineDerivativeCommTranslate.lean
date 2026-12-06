-- Prove2me | Definitions.hex_44.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeCommTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:44:54.1936+00:00
-- url     : https://prove2.me/theorems/44a11c45-8f37-580f-9fcd-937f7c763978
-- title:
--   Line Derivative Comm Translate
-- statement:
--   Definitions and structural lemmas for Line Derivative Comm Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeCommTranslate.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
namespace GlobalTheory.LineDerWord
noncomputable def nd : (k : ℕ) → ((Fin k → ℝ) → ℂ) → ℂ
  | 0, h => h Fin.elim0
  | k + 1, h => deriv (fun s : ℝ => nd k (fun s' => h (Fin.cons s s'))) 0
end GlobalTheory.LineDerWord
namespace GlobalTheory.LineDerWord
end GlobalTheory.LineDerWord
namespace GlobalTheory.LineDerWord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
end GlobalTheory.LineDerWord
namespace GlobalTheory.LineDerWord
end GlobalTheory.LineDerWord


