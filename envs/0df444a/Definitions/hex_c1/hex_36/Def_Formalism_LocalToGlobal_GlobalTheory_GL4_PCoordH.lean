-- Prove2me | Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T16:05:16.547089+00:00
-- url     : https://prove2.me/theorems/c1362599-dfa5-57fe-bffd-4034a4b60606
-- title:
--   PCoord H
-- statement:
--   Definitions and structural lemmas for PCoord H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
section Norm
variable {E : Type} [Field E] [NumberField E]
end Norm
section Had
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions
def GramFac (S : HSpace E) : Prop :=
  ∀ φ : E →+* ℂ, ∃ (m : Type) (_ : Fintype m) (ℓ : S.V → m → ℂ) (s : ℂ), ‖s‖ = 1 ∧
    ∀ x y, φ (S.hT x y) = s * (star (ℓ x) ⬝ᵥ ℓ y)
end Had
section Coord
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
end Coord
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
end


