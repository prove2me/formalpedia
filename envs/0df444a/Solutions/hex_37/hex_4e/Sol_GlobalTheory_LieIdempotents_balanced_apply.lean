-- Prove2me | solution 1 for GlobalTheory.LieIdempotents.balanced_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:29.961734+00:00
-- url     : https://prove2.me/submissions/635aa568-3082-4eda-9372-d7209864d953

import Mathlib
import Definitions.hex_6a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalEigenIdempotentsOfSeparability

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.LieIdempotents
namespace GlobalTheory.LieIdempotents
theorem _root_.solution {K : Type} {M : Type*} [CommRing K] [AddCommGroup M] (k : ℕ) (u v : Fin k → K)
    (hyp : ∀ c : K, ∑ j, (c * u j) ⊗ₜ[ℤ] v j = ∑ j, u j ⊗ₜ[ℤ] (v j * c))
    (B : K →+ K →+ M) (c : K) : ∑ j, B (c * u j) (v j) = ∑ j, B (u j) (v j * c) := by
  have hB : ∀ (r : ℤ) (m n : K), B (r • m) n = B m (r • n) := by
    intro r m n; rw [map_zsmul, map_zsmul]; rfl
  have := congrArg (TensorProduct.liftAddHom B hB) (hyp c)
  simpa [map_sum, TensorProduct.liftAddHom_tmul] using this
end GlobalTheory.LieIdempotents
