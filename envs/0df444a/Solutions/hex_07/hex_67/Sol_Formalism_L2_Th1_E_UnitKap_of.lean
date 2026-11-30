-- Prove2me | solution 1 for Formalism.L2.Th1.E.UnitKap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:05:12.218246+00:00
-- url     : https://prove2.me/submissions/8a2e2ccd-745e-4752-a12c-294cf84457d7

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open unitAtAlt WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
namespace Formalism.L2.Th1.E
theorem _root_.solution (hN : NonsingNorm) : UnitKap := by
  intro K _ _ _ W hW P hP hPP hx hy
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hyeq : y = W.toAffine.negY x y := by
      by_contra hyne
      rw [add_self_of_Y_ne hyne] at hPP
      first
      | cases hPP
      | exact absurd hPP (by simp)
    have hpsi : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      simp only [negY] at hyeq
      linear_combination hyeq
    refine ⟨hpsi, ?_⟩
    rcases hN K W hW x y hx hy h.1 with h1 | h1
    · rw [hpsi, norm_zero] at h1
      exact absurd h1 zero_ne_one
    · exact h1
end Formalism.L2.Th1.E
