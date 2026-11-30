-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partner_fourth_second_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:43.359389+00:00
-- url     : https://prove2.me/submissions/49578c66-8a14-4698-b71d-d2245b1440ac

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_2b.hex_77.Thm_Formalism_ExponentWindows_E_pullback_lemma_holds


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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
theorem _root_.solution : XMulIffOf := by
  intro O _ B n _ V _ _ L c ell hh H r S h5 hH hM hU x
  have hNW : L.N c ≤ L.W c ell (Formalism.ExponentWindows.abelian₂ B.p H ell) := pullback_lemma_holds O B n V L c ell hh H h5 hH
  constructor
  · intro hx
    obtain ⟨u, hu, hue⟩ := mem_sm.1 hx
    refine ⟨mem_sm.2 ⟨u, hNW hu, hue⟩, fun s hs => ?_⟩
    have : x = (X : PowerSeries O) • (⟨u, hNW hu⟩ : ↥(L.W c ell (Formalism.ExponentWindows.abelian₂ B.p H ell))) :=
      Subtype.ext hue.symm
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ ((hM ⟨u, hNW hu⟩).1 hu s hs)
  · rintro ⟨hx, hl⟩
    obtain ⟨u, hu, hue⟩ := mem_sm.1 hx
    have : x = (X : PowerSeries O) • (⟨u, hu⟩ : ↥(L.W c ell (Formalism.ExponentWindows.abelian₂ B.p H ell))) :=
      Subtype.ext hue.symm
    refine mem_sm.2 ⟨u, (hM ⟨u, hu⟩).2 fun s hs => ?_, hue⟩
    have h1 := hl s hs
    rw [this, map_smul] at h1
    exact (hU s hs).1 _ h1
end Formalism.ExponentWindows.E
