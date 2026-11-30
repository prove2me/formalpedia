-- Prove2me | Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:35:38.950927+00:00
-- url     : https://prove2.me/theorems/bbbfcb3f-d710-532b-becd-cf352c6ccfc3
-- title:
--   PMs Frame
-- statement:
--   Definitions and structural lemmas for PMs Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsFrame.lean

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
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
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
section Frames
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def mulDual (S : HSpace E) (M : ℕ) (L : Submodule (𝓞 E) S.V) : AddSubgroup S.V :=
  (dualSub S L).map (DistribSMul.toAddMonoidHom S.V (M : E))
def IsoLat (S : HSpace E) (L L' : Submodule (𝓞 E) S.V) : Prop :=
  ∃ γ : S.V ≃ₗ[E] S.V, (∀ x y, S.hT (γ x) (γ y) = S.hT x y) ∧ ∀ x, x ∈ L ↔ γ x ∈ L'
end Frames
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


