-- Prove2me | solution 1 for Formalism.ExponentWindows.E.extension_good_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:50.822164+00:00
-- url     : https://prove2.me/submissions/363cab92-17d8-4452-8827-ba76fa1946cc

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_01.hex_a1.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_lattice_exponent_property_mono
import Theorems.hex_0c.hex_97.Thm_Formalism_ExponentWindows_E_lattice_induction_lemma_holds
import Theorems.hex_2b.hex_77.Thm_Formalism_ExponentWindows_E_pullback_lemma_holds
import Theorems.hex_01.hex_19.Thm_Formalism_ExponentWindows_E_saturation_holds_alt
import Theorems.hex_85.hex_0f.Thm_Formalism_ExponentWindows_E_extension_complete_holds
import Theorems.hex_a0.hex_74.Thm_Formalism_ExponentWindows_E_extension_generated_holds
import Theorems.hex_9d.hex_7f.Thm_Formalism_ExponentWindows_E_saturation_first_form_holds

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : ExtGoodOf := by
  intro O _ _ _ ϖ B n _ Cu j M g G rr Mi hi H V₂ V₀ _ _ _ _ L₂ L₀ e₀ Y hϖ hd h0 h3 hG hlift hP9
    hP6 hX hM5 hh5 hthin hH hfree hfrob
  have hsat := saturation_first_form_holds O ϖ B j M g hϖ hd h0 h3
  exact ⟨hlift, hP9, extension_complete_holds O B n V₂ V₀ L₂ L₀ Y hP6 hX,
    fun c hc => lattice_induction_lemma_holds O B n j M g G Y.VY Y.LY c (by omega)
      (fun k h1 h2 => lattice_exponent_property_mono Y.LY (hM5 _) (hthin c hc k h1 h2)),
    fun c hc => saturation_holds_alt O B n j _ Y.VY Y.LY c hsat (hfree c hc),
    fun c hc => pullback_lemma_holds O B n Y.VY Y.LY c (Cu.ell c) (fun s => hi (c - (s : ZMod n))) (H c)
      (fun s _ => hh5 _) (hH c hc),
    fun c hc => extension_generated_holds O B n V₂ V₀ L₂ L₀ Y _ _ _ hP6 (hfrob c hc)⟩
end Formalism.ExponentWindows.E
