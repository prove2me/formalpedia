-- Prove2me | Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T20:45:41.36979+00:00
-- url     : https://prove2.me/theorems/73ee04d5-b0cf-5d88-9dd4-41a3bf55f518
-- title:
--   Fock Action Vanishing
-- statement:
--   Definitions and structural lemmas for Fock Action Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
section Comp
variable {P Q R S : ℕ}
def Yv (v u : Fin Q → ℂ) : Mat P Q := Matrix.fromBlocks 0 0 0 (Matrix.vecMulVec v u)
def dl (v : Fin Q → ℂ) (w : Fin R → ℂ) : Ix P Q × Ix R S → ℂ
  | (.inr a, .inl x) => v a * w x
  | _ => 0
def path (pt : Ix P Q × Ix R S → ℂ) (v : Fin Q → ℂ) (w : Fin R → ℂ) : Ix P Q × Ix R S → Polynomial ℂ :=
  fun l => Polynomial.C (pt l) - (1 - Polynomial.X) * Polynomial.C (dl v w l)
end Comp
end GlobalTheory.NoFixOne


