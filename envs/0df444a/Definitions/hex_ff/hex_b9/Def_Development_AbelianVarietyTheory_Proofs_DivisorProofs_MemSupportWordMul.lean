-- Prove2me | Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:31:13.400467+00:00
-- url     : https://prove2.me/theorems/ffb9e541-aea8-50e3-92a4-253b0eb42d91
-- title:
--   Mem Support Word Mul
-- statement:
--   Definitions and structural lemmas for Mem Support Word Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
namespace GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
def wordMul (w z : List (ℝ → GAd σ J) →₀ ℂ) : List (ℝ → GAd σ J) →₀ ℂ :=
  w.sum fun l a => z.sum fun l' b => Finsupp.single (l ++ l') (a * b)
end GlobalTheory.UAut
end


