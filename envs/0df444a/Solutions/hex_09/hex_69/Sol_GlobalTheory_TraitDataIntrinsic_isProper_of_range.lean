-- Prove2me | solution 1 for GlobalTheory.TraitDataIntrinsic.isProper_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:17.439189+00:00
-- url     : https://prove2.me/submissions/186a9dd4-b774-4aab-89f2-ca2460627b44

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_73.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_LocalFramePowerSections
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_96.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DataAtTraitsOfTraitData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TraitDataIntrinsic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)
namespace GlobalTheory.TraitDataIntrinsic
theorem _root_.solution {X S X' S' : Scheme.{0}} {p : X ⟶ S} {p' : X' ⟶ S'} {χ : S' ⟶ S} {F : X' ⟶ X}
    (h : IsPullback F p' p χ) (U : S.Opens) [IsProper (p ∣_ U)] (hU : Set.range χ ⊆ U) : IsProper p' := by
  have h₁ := (isPullback_morphismRestrict p U).flip
  have e : IsOpenImmersion.lift U.ι χ (by rwa [Scheme.Opens.range_ι]) ≫ U.ι = χ := IsOpenImmersion.lift_fac _ _ _
  rw [← e] at h
  have w := h.w
  rw [← Category.assoc] at w
  exact MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_right (by rw [h₁.lift_fst]; exact h) (h₁.lift_snd _ _ w) h₁) ‹_›
end GlobalTheory.TraitDataIntrinsic
