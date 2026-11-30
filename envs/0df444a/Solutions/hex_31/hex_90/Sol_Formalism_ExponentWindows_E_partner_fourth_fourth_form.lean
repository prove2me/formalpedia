-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partner_fourth_fourth_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:17.071487+00:00
-- url     : https://prove2.me/submissions/c2899684-7b12-402c-a046-a49dd4253358

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : LiftsDivisibleOf := by
  intro O _ B n V₁ V₂ _ _ _ _ L₁ L₂ h c ell g rr hI₁ hI₂ hW x hx
  set T := B.Th ell g with hT
  have hx' : T • x ∈ L₂.N c := hx
  obtain ⟨y, hy, hfy⟩ := hW _ hx'
  obtain ⟨x₁, hx₁⟩ := hI₁.2 y
  have hx₁' : T • x₁ = y := hx₁
  subst hx₁'
  refine ⟨x₁, hy, ?_⟩
  apply hI₂.1
  show T • h.f x₁ = T • (B.lc ^ rr • x)
  rw [← map_smul, hfy, smul_comm]
end Formalism.ExponentWindows.E
