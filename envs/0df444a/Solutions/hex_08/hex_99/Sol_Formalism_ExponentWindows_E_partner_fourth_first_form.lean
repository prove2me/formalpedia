-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partner_fourth_first_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:35.96206+00:00
-- url     : https://prove2.me/submissions/b2521bbb-b310-4497-886b-f1a1eebd1d35

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a2.hex_f7.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_Th_iff
import Theorems.hex_2b.hex_05.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_mem_dv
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
theorem _root_.solution : DivisibleIffOf := by
  intro O _ B n _ V _ _ L c ell hh H r S g h5 hH hM hU
  constructor
  · intro x hx
    have hx' : B.Th ell g • x ∈ L.N c := hx
    have h1 := pullback_lemma_holds O B n V L c ell hh (fun s => H s - g) h5 (fun s hs => by
      have := hH s hs
      omega) hx'
    rw [mem_dv, smul_smul] at h1
    change Formalism.ExponentWindows.abelian₂ B.p H ell • x ∈ L.pull (c - (ell : ZMod n)) ell
    have : Formalism.ExponentWindows.abelian₂ B.p H ell = (∏ s ∈ Finset.range ell, B.p s ^ (H s - g)) * B.Th ell g := by
      simp only [Formalism.ExponentWindows.abelian₂, Base.Th]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s hs => ?_
      have := hH s (Finset.mem_range.1 hs)
      rw [← pow_add]
      congr 1
      omega
    rw [this]
    exact h1
  · intro x
    have h1 := hM (B.Th ell g • x)
    have h2 : ((B.Th ell g • x : ↥(L.W c ell (Formalism.ExponentWindows.abelian₂ B.p H ell))) : V) =
        B.Th ell g • (x : V) := rfl
    rw [h2] at h1
    rw [mem_dv, h1]
    refine forall₂_congr fun s hs => ?_
    rw [map_smul, Th_iff S hU hs, mem_dv]
end Formalism.ExponentWindows.E
