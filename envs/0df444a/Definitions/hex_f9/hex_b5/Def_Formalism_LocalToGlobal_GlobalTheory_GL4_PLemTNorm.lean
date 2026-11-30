-- Prove2me | Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:04:54.562429+00:00
-- url     : https://prove2.me/theorems/f9b57830-859d-4e01-87e8-64a95a9eccbe
-- title:
--   PLem TNorm
-- statement:
--   Definitions and structural lemmas for PLem TNorm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTNorm.lean

import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def bIdeal (S : HSpace E) (L : Submodule (𝓞 E) S.V) (z : S.V) : Ideal (𝓞 E) :=
  L.comap (LinearMap.toSpanSingleton (𝓞 E) S.V z) ⊓ differentIdeal ℤ (𝓞 E)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT


