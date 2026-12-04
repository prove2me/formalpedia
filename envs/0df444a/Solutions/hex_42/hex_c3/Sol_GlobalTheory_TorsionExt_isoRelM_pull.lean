-- Prove2me | solution 1 for GlobalTheory.TorsionExt.isoRelM_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:41.013263+00:00
-- url     : https://prove2.me/submissions/112f9267-f628-461f-92a6-571f7a90b64e

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_ea.hex_3b.Thm_GlobalTheory_FieldBaseChange_isoRelM_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
namespace GlobalTheory.TorsionExt
theorem _root_.solution {Y Y' Y'' X₁ X₂ Z Z' : Scheme.{0}} {L₁ : LB X₁} {L₂ : LB X₂} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {w : LB.Iso (L₁.pull f₁) (L₂.pull f₂)} {m : Y' ⟶ Y} {k : ℕ} {g₁ : Z ⟶ X₁} {h : Y' ⟶ Z} {g₂ : Y' ⟶ X₂}
    {S S' : Type} [CommRing S] [CommRing S'] {f : S →+* S'}
    {π : Z ⟶ Spec (CommRingCat.of S)} {π' : Z' ⟶ Spec (CommRingCat.of S')}
    {ϖ : Y' ⟶ Spec (CommRingCat.of S)} {ϖ' : Y'' ⟶ Spec (CommRingCat.of S')}
    {a : SecOver π (LB.LinComb L₁ (K := Fin 1) (fun _ => g₁) (fun _ => (k : ℤ)))}
    {b : SecOver ϖ (LB.LinComb L₂ (K := Fin 1) (fun _ => g₂) (fun _ => (k : ℤ)))}
    (H : GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m k g₁ h a g₂ (𝟙 _) b) {q : Z' ⟶ Z} {n : Y'' ⟶ Y'}
    (hq : q ≫ π = π' ≫ Spec.map (CommRingCat.ofHom f)) (hn : n ≫ ϖ = ϖ' ≫ Spec.map (CommRingCat.ofHom f))
    {g₁' : Z' ⟶ X₁} {g₂' : Y'' ⟶ X₂} (e₁ : ∀ _ : Fin 1, g₁' = q ≫ g₁) (e₂ : ∀ _ : Fin 1, g₂' = n ≫ g₂)
    {m' : Y'' ⟶ Y} (hm : n ≫ m = m') {h' : Y'' ⟶ Z'} (hh : h' ≫ q = n ≫ h) :
    GeneratorPullback.IsoRelM L₁ L₂ f₁ f₂ w m' k g₁' h'
      (pullOver L₁ (fun _ => (k : ℤ)) (φ := fun _ : Fin 1 => g₁) (φ' := fun _ => g₁') hq e₁ a) g₂' (𝟙 _)
      (pullOver L₂ (fun _ => (k : ℤ)) (φ := fun _ : Fin 1 => g₂) (φ' := fun _ => g₂') hn e₂ b) := by
  subst hm
  have c₁ : h' ≫ g₁' = (n ≫ m) ≫ f₁ := by rw [e₁ 0, ← Category.assoc, hh, Category.assoc, H.1, Category.assoc]
  have c₂ : 𝟙 _ ≫ g₂' = (n ≫ m) ≫ f₂ := by
    rw [e₂ 0, Category.id_comp, Category.assoc, ← H.2.1, Category.id_comp]
  refine (isoRelM_iff w _ k _ c₁ _ c₂ _ _).2 fun y i₂ i₁ h₂ h₁ => ?_
  have K := (isoRelM_iff w _ k _ H.1 _ H.2.1 _ _).1 H _ (𝟙 _ ≫ n) y i₂ i₁ h₂ h₁
  rw [Category.comp_id, Category.assoc, Category.assoc, ← hh, ← Category.assoc _ h'] at K
  rw [Category.comp_id]
  refine (gs_pullFn hn _ _ _ y (mem_wchart.2 fun _ => ?_)).trans (K.trans (congrArg _ ?_))
  · exact (congrArg (fun q : _ ⟶ X₂ => q y ∈ L₂.U i₂) c₂).mpr h₂
  · refine Eq.symm (gs_pullFn hq _ _ _ y (mem_wchart.2 fun _ => ?_))
    exact (congrArg (fun q : _ ⟶ X₁ => q y ∈ L₁.U i₁) c₁).mpr h₁
end GlobalTheory.TorsionExt
