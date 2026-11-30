-- Prove2me | Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:20:05.534148+00:00
-- url     : https://prove2.me/theorems/b60aeaa8-2a0a-5085-85d1-aa41181d434a
-- title:
--   PShort Span
-- statement:
--   Definitions and structural lemmas for PShort Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortSpan.lean

import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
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
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
section ShortSpan
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def ShortSpan (S : HSpace E) (q : ℕ) (ρ : ℝ) : Prop :=
  ∀ L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L → LatT S q L →
    Submodule.span E {x | x ∈ L ∧ meanAbs (S.hT x x) ≤ ρ} = ⊤
end ShortSpan
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


