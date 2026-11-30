-- Prove2me | solution 1 for GlobalTheory.Ex.RealAt.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:38.515056+00:00
-- url     : https://prove2.me/submissions/e6ba8499-c670-444d-a795-f39515056bc4

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Ex
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
attribute [instance] Mdl.ring Mdl.dom Mdl.loc Mdl.alg
namespace GlobalTheory.Ex
namespace RealAt
theorem _root_.solution {Y : Model Xo c β} {a : ArcIn D l β O' b} {R₁ R₂ : Type} [CommRing R₁] [IsDomain R₁] [CommRing R₂]
    [IsDomain R₂] {g : PowerSeries O' →+* R₁} {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c} (hR : RealAt Y a g y₁) (h : R₁ →+* R₂)
    (h' : FractionRing R₁ →+* FractionRing R₂) (hf : h.Finite) (hh : ∀ r, h' (algebraMap R₁ _ r) = algebraMap R₂ _ (h r)) :
    RealAt Y a (h.comp g) (spMap h' ≫ y₁) := by
  refine ⟨hR.1.comp h h' hf hh, fun C _ _ _ _ _ gam u h₁ h₂ h₃ h₄ => ?_⟩
  obtain ⟨A, r, o, p₁, p₂, p₃, p₄⟩ := hR.2 C (gam.comp h') u
    (fun x => by rw [h₁, RingHom.comp_apply, RingHom.comp_apply, hh])
    (fun r => by rw [RingHom.comp_apply, hh]; exact h₂ _)
    (by rw [h₃, RingHom.comp_apply, RingHom.comp_apply, hh]) h₄
  refine ⟨A, r, o, p₁, p₂, ?_, p₄⟩
  rwa [spMap_comp', Category.assoc] at p₃
end RealAt
end GlobalTheory.Ex
