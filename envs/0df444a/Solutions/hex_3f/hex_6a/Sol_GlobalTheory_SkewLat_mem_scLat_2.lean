-- Prove2me | solution 2 for GlobalTheory.SkewLat.mem_scLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:22.733654+00:00
-- url     : https://prove2.me/submissions/9a0aa7cd-5d34-4fc0-af9b-c413cee2836c

import Mathlib
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPairLat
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
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SkewLat
variable {E : Type} [Field E] [NumberField E]
theorem solution {n : ℕ} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {Λ : Submodule (𝓞 E) (Fin n → E)} {y : Fin n → E} :
    y ∈ scLat 𝔞 Λ ↔ ∀ c ∈ 𝔞⁻¹, c • y ∈ Λ := by 
  exact Iff.rfl
