-- Prove2me | Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImage
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:48:42.025847+00:00
-- url     : https://prove2.me/theorems/f406878d-83f9-4637-9264-0a974a6b6403
-- title:
--   Finrank Span Image
-- statement:
--   Definitions and structural lemmas for Finrank Span Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImage.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
namespace GlobalTheory.RatSpan
section Lin
variable {K' V' W : Type} [Field K'] [AddCommGroup V'] [Module K' V'] [AddCommGroup W] [Module ℂ W]
  {σ' : K' →+* ℂ} (j' : V' →ₛₗ[σ'] W)
end Lin
section Main
variable {K K' V V' W : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V']
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {σ : K →+* ℂ} {σ' : K' →+* ℂ}
end Main
end GlobalTheory.RatSpan


