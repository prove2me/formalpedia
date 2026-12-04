-- Prove2me | Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:53:26.89591+00:00
-- url     : https://prove2.me/theorems/ddbe8717-0e03-52f6-a865-ee13ed85549a
-- title:
--   Character Component Degree Lower Bound
-- statement:
--   Definitions and structural lemmas for Character Component Degree Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FockLowDeg
open MvPolynomial Formalism.BasicNotions.TH
def cartanVal {P Q R S : ℕ} (a : Ix P Q) (α : Ln P Q R S →₀ ℕ) : ℂ :=
  ∑ c, lineSign a c * (((α (a, c) : ℕ) : ℂ) + 1 / 2)
end GlobalTheory.FockLowDeg
end


