-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.extGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:40.702946+00:00
-- url     : https://prove2.me/submissions/528b6508-d4cb-40af-8f4f-68303f973201

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_3f.hex_05.Thm_Formalism_ExponentWindows_E_Prim_dvd_ell
import Theorems.hex_03.hex_b3.Thm_Formalism_ExponentWindows_E_Prim_ell_ne
import Theorems.hex_b4.hex_1c.Thm_Formalism_ExponentWindows_E_Prim_unit_phiFree
import Theorems.hex_16.hex_9c.Thm_Formalism_ExponentWindows_E_Prim_unit_xReg
import Theorems.hex_85.hex_0f.Thm_Formalism_ExponentWindows_E_extension_complete_holds
import Theorems.hex_a0.hex_74.Thm_Formalism_ExponentWindows_E_extension_generated_holds
import Theorems.hex_0c.hex_97.Thm_Formalism_ExponentWindows_E_lattice_induction_lemma_holds
import Theorems.hex_2b.hex_77.Thm_Formalism_ExponentWindows_E_pullback_lemma_holds
import Theorems.hex_9d.hex_7f.Thm_Formalism_ExponentWindows_E_saturation_first_form_holds
import Theorems.hex_01.hex_19.Thm_Formalism_ExponentWindows_E_saturation_holds_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (hB : PrimBase B ϖ e)
    {Cu : Cuts n} {j g G rr : ℕ} (hG : G ≤ g) (M : ℕ) {H : ZMod n → ℕ → ℕ}
    {V₂ V₀ : Type} [AddCommGroup V₂] [Module (PowerSeries O) V₂] [AddCommGroup V₀]
    [Module (PowerSeries O) V₀] {L₂ : Lat B n V₂} {L₀ : Lat B n V₀} {e₀ : V₀}
    (hU : PrimUnit L₀ e₀) {Y : Ext L₂ L₀} (hY : PrimExt Y e₀ Cu j G rr H) :
    Y.Good e₀ Cu (LamOf B Cu H) j M g rr := by
  have hsat := saturation_first_form_holds O ϖ B j M g hϖ (dvd_ell hB.one_le_e hB.assoc) (ell_ne hϖ hB.assoc)
    hB.e3
  exact ⟨hY.lift, hY.p9, extension_complete_holds O B n V₂ V₀ L₂ L₀ Y hY.p6 (unit_xReg hU),
    fun c hc => lattice_induction_lemma_holds O B n j M g G Y.VY Y.LY c (by omega) (hY.frobeniusBounded_after c hc),
    fun c hc => saturation_holds_alt O B n j _ Y.VY Y.LY c hsat (hY.pullFree c hc),
    fun c hc => pullback_lemma_holds O B n Y.VY Y.LY c (Cu.ell c) (H c) (H c) (hY.frobeniusCobounded_arc c hc)
      (fun _ _ => le_rfl),
    fun c _ => extension_generated_holds O B n V₂ V₀ L₂ L₀ Y _ _ _ hY.p6 (unit_phiFree hϖ hB hU _ _)⟩
end Formalism.ExponentWindows.E.Prim
