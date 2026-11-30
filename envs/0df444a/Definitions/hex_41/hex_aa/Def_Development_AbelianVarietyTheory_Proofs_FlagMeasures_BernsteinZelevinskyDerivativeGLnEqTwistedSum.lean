-- Prove2me | Definitions.hex_41.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSum
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BernsteinZelevinskyDerivativeGLnEqTwistedSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:57:29.991819+00:00
-- url     : https://prove2.me/theorems/41aa9110-0eb9-49eb-9b71-376722087422
-- title:
--   Bernstein Zelevinsky Derivative GLn Eq Twisted Sum
-- statement:
--   Definitions and structural lemmas for Bernstein Zelevinsky Derivative GLn Eq Twisted Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BernsteinZelevinskyDerivativeGLnEqTwistedSum.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
namespace GlobalTheory.GLm.DerFormula
variable {g : ℕ} [Fact g.Prime]
def ofUpper {N : ℕ} (f : {p : Fin N × Fin N // p.1 < p.2} → ZMod g) : Mt g N :=
  fun a b => if h : a < b then f ⟨(a, b), h⟩ else if a = b then 1 else 0
end GlobalTheory.GLm.DerFormula
namespace GlobalTheory.GLm
open DerFormula
end GlobalTheory.GLm


