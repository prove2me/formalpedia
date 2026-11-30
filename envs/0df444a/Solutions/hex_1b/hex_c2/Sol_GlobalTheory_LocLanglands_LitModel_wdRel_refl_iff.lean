-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.wdRel_refl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:59.835622+00:00
-- url     : https://prove2.me/submissions/42899529-70f0-4922-a954-7656cbba0cfe

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_2a.hex_7d.Thm_GlobalTheory_LocLanglands_LitModel_weilRel_refl_iff
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LitModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.LocLanglands.LitModel
theorem _root_.solution (y y' : WD h) : WDRel (RingEquiv.refl Ω) y y' ↔ y = y' := by
  constructor
  · rintro ⟨n, b, b', rfl, rfl, hN, hρ⟩
    exact WD.sound ⟨.refl _ _, fun σ v => by rw [hρ σ σ fun _ => rfl]; rfl, fun v => by rw [hN]; rfl⟩
  · rintro rfl
    obtain ⟨n, b, rfl⟩ := y.exists_rep
    exact ⟨n, b, b, rfl, rfl, rfl, fun σ σ' H => by rw [(weilRel_refl_iff σ σ').1 H]⟩
end GlobalTheory.LocLanglands.LitModel
