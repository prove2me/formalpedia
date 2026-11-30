-- Prove2me | Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:32:04.547636+00:00
-- url     : https://prove2.me/theorems/e029d6b7-22b7-439c-a4c4-c05e31d1b38f
-- title:
--   Extension Embedding Algebra Map
-- statement:
--   Definitions and structural lemmas for Extension Embedding Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ExtensionEmbeddingAlgebraMap.lean

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace PI.InfTypeCharW
def normalize : ℂˣ →* ℂˣ where
  toFun z := Units.mk0 ((z : ℂ) / ((‖(z : ℂ)‖ : ℝ) : ℂ))
    (div_ne_zero z.ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr z.ne_zero)))
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul]
    rw [mul_div_mul_comm]
variable {L : Type} [Field L] [NumberField L]
end PI.InfTypeCharW


