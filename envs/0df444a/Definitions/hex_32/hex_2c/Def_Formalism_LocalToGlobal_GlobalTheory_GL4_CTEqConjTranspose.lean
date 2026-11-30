-- Prove2me | Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:01:48.453586+00:00
-- url     : https://prove2.me/theorems/322c7fab-1d0d-5b71-82aa-87a7d941ce43
-- title:
--   CTEq Conj Transpose
-- statement:
--   Definitions and structural lemmas for CTEq Conj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CTEqConjTranspose.lean

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
section CSMat
variable {ι : Type} [Fintype ι]
end CSMat
section CSSpace
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end CSSpace
section CSRecord
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def FrameCoordAt (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (S : HSpace D.host.E) (q n : ℕ) : Prop :=
  ShortFrame S q (msRho D u C₀ n) ∧ CoordCount S q (msRho D u C₀ n) (coordinateLogBound D u C₀ n)
end CSRecord
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


