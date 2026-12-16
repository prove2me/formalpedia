-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.IsScaleStable.inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:13.802525+00:00
-- url     : https://prove2.me/submissions/678fd593-36db-4814-a991-3e4d455e7c42

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton
namespace IsScaleStable
theorem _root_.solution {n : ℕ} {S T : Set (EuclideanSpace ℂ (Fin n))} (hS : IsScaleStable S)
    (hT : IsScaleStable T) : IsScaleStable (S ∩ T) :=
  fun y hy t ht => ⟨hS y hy.1 t ht, hT y hy.2 t ht⟩
end IsScaleStable
end GlobalTheory.CompanionTheory.Ar.Short.Crofton
