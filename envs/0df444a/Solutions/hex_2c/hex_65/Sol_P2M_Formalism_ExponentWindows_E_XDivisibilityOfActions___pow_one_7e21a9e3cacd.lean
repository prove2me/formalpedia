-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_XDivisibilityOfActions___pow_one_7e21a9e3cacd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:06.80714+00:00
-- url     : https://prove2.me/submissions/f21f3385-7d2e-4eaf-b419-20c463096e50

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.XDivisibilityOfActions
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {B : Base O} {x : PowerSeries O}
    (h : ∃ a : PowerSeries O, B.γ x = x * (1 + X * a)) (k : ℕ) :
    ∃ a : PowerSeries O, B.γ (x ^ k) = x ^ k * (1 + X * a) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := ih
    exact ⟨a + b + X * a * b, by rw [pow_succ, map_mul, ha, hb]; ring⟩
end Formalism.ExponentWindows.E.XDivisibilityOfActions
