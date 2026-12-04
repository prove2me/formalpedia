-- Prove2me | solution 1 for GlobalTheory.AdelicSvN.fromBlocks_mulVec_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:48.375768+00:00
-- url     : https://prove2.me/submissions/35bb75e7-8286-4889-95ed-3155c0f0524d

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_8f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.AdelicSvN
namespace GlobalTheory.AdelicSvN
theorem _root_.solution {F : Type} [Field F] {κ : Type} [Fintype κ]
    (A B C D : Matrix κ κ F) (v : κ ⊕ κ → F) :
    (Matrix.fromBlocks A B C D *ᵥ v) ∘ Sum.inl = A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr) := by
  rw [Matrix.fromBlocks_mulVec]; rfl
end GlobalTheory.AdelicSvN
