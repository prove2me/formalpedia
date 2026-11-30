-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.ClosedP.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:36:22.118486+00:00
-- url     : https://prove2.me/submissions/f5a436d7-2f52-4b68-8a97-080fcdf3e6f5

import Definitions.hex_03.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIOfLatticeFunctorComparison
import Definitions.hex_81.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TheoremIFamilyOfClosedForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
namespace ClosedP
theorem _root_.solution {P Q : ℝ → ℝ → ℝ → Prop} (h : ClosedP P) (hPQ : ∀ a b c, P a b c → Q a b c) : ClosedP Q := by
  obtain ⟨T0, hT0, h0⟩ := h
  refine ⟨T0, hT0, fun C₀ hC₀ => ?_⟩
  obtain ⟨T2, C, hT2, hC, h1⟩ := h0 C₀ hC₀
  exact ⟨T2, C, hT2, hC, fun CH hCH => hPQ _ _ _ (h1 CH hCH)⟩
end ClosedP
end Formalism.MainNotions.flipOneThree.Pf
