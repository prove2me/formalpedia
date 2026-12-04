-- Prove2me | Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:01:25.748626+00:00
-- url     : https://prove2.me/theorems/8f300d16-09bf-5a2c-b0fb-a31e50240bc1
-- title:
--   Symplectic Generator Preserves Form
-- statement:
--   Definitions and structural lemmas for Symplectic Generator Preserves Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticGeneratorPreservesForm.lean

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
namespace GlobalTheory.AdelicSvN
def sympForm {F : Type} [Field F] {κ : Type} [Fintype κ] (v w : κ ⊕ κ → F) : F :=
  (v ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inr) - (w ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inr)
end GlobalTheory.AdelicSvN


