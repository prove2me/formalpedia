-- Prove2me | solution 1 for GlobalTheory.QuotGlue.overlap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:37:51.02302+00:00
-- url     : https://prove2.me/submissions/fb8c262c-63cc-46c1-a63c-5cf35d839dbf

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_26.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsogOfSurjectiveBaseChange
import Definitions.hex_50.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObject
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientOfOpenCoverReducedBase
import Theorems.hex_5a.hex_dc.Thm_GlobalTheory_QuotGlue_exists_pull
import Theorems.hex_98.hex_4c.Thm_GlobalTheory_QuotGlue_exists_restrict
import Theorems.hex_a7.hex_d2.Thm_GlobalTheory_T_heckeQuotient_classifyingMap_isogeny_unique
import Theorems.hex_35.hex_36.Thm_GlobalTheory_heckeSets_pull
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.QuotGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
theorem solution (Xo : Moduli D l) {𝔓 : Ideal (𝓞 E)} {p i : ℕ} {S V₁ V₂ : Scheme.{0}} [IsReduced S]
    {s : S ⟶ Sp (KA l)} {o : Ob D l s} {K : Set o.t.G.left} (hA : admitted l 𝔓 p) (hH : HeckeSet D o.t 𝔓 p i K)
    {f₁ : V₁ ⟶ S} {f₂ : V₂ ⟶ S} [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    {o₁ a₁ : Ob D l (f₁ ≫ s)} {o₂ a₂ : Ob D l (f₂ ≫ s)} (m₁ : ObjMap o₁ o f₁) (m₂ : ObjMap o₂ o f₂)
    {ψ₁ : o₁.t.G ⟶ a₁.t.G} {ψ₂ : o₂.t.G ⟶ a₂.t.G} (hI₁ : IsIsog o₁ a₁ p ψ₁) (hI₂ : IsIsog o₂ a₂ p ψ₂)
    (hK₁ : KerSet ψ₁ (m₁.cm.F ⁻¹' K)) (hK₂ : KerSet ψ₂ (m₂.cm.F ⁻¹' K)) {c₁ : V₁ ⟶ Xo.X} {c₂ : V₂ ⟶ Xo.X}
    (hc₁ : c₁ ≫ Xo.s = f₁ ≫ s) (hc₂ : c₂ ≫ Xo.s = f₂ ≫ s) (n₁ : ObjMap a₁ Xo.univ c₁) (n₂ : ObjMap a₂ Xo.univ c₂) :
    pullback.fst f₁ f₂ ≫ c₁ = pullback.snd f₁ f₂ ≫ c₂ ∧
      pullback.fst m₁.cm.F m₂.cm.F ≫ ψ₁.left ≫ n₁.cm.F = pullback.snd m₁.cm.F m₂.cm.F ≫ ψ₂.left ≫ n₂.cm.F := by
  let g : pullback f₁ f₂ ⟶ S := pullback.fst f₁ f₂ ≫ f₁
  have : IsReduced (pullback f₁ f₂) := isReduced_of_isOpenImmersion g
  have e₂ : pullback.snd f₁ f₂ ≫ f₂ = g := pullback.condition.symm
  obtain ⟨oT, ⟨mT⟩⟩ := exists_pull g rfl o
  have hs₁ : pullback.fst f₁ f₂ ≫ f₁ ≫ s = g ≫ s := (Category.assoc _ _ _).symm
  have hs₂ : pullback.snd f₁ f₂ ≫ f₂ ≫ s = g ≫ s := by rw [← e₂, Category.assoc]
  obtain ⟨r₁, b₁, χ₁, k₁, hr₁, hJ₁, hL₁, hk₁⟩ := exists_restrict m₁ hI₁ hK₁ n₁ mT (pullback.fst f₁ f₂) rfl hs₁
  obtain ⟨r₂, b₂, χ₂, k₂, hr₂, hJ₂, hL₂, hk₂⟩ := exists_restrict m₂ hI₂ hK₂ n₂ mT (pullback.snd f₁ f₂) e₂ hs₂
  have hHT := ((GlobalTheory.heckeSets_pull E H D 𝔓 p i S _ o.t oT.t g mT.toSABMap o.proper).2 K).1 hH
  obtain ⟨h₁, h₂⟩ := GlobalTheory.T.heckeQuotient_classifyingMap_isogeny_unique E H D l Xo 𝔓 p i _ (g ≫ s) oT b₁ b₂ χ₁ χ₂ _ _ _ k₁ k₂ hA hHT
    (by rw [Category.assoc, hc₁, hs₁]) (by rw [Category.assoc, hc₂, hs₂]) hJ₁ hJ₂ hL₁ hL₂
  refine ⟨h₁, ?_⟩
  have h₃ : r₁ ≫ ψ₁.left ≫ n₁.cm.F = r₂ ≫ ψ₂.left ≫ n₂.cm.F := hk₁.symm.trans (Eq.trans h₂ hk₂)
  have io₁ : IsOpenImmersion m₁.cm.F :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) m₁.cart.1.flip inferInstance
  have io₂ : IsOpenImmersion m₂.cm.F :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) m₂.cart.1.flip inferInstance
  let t : pullback m₁.cm.F m₂.cm.F ⟶ pullback f₁ f₂ :=
    pullback.lift (pullback.fst _ _ ≫ o₁.t.G.hom) (pullback.snd _ _ ≫ o₂.t.G.hom) (by
      rw [Category.assoc, Category.assoc, ← m₁.cart.1.w, ← m₂.cart.1.w, pullback.condition_assoc])
  let w : pullback m₁.cm.F m₂.cm.F ⟶ oT.t.G.left := mT.cart.1.lift (pullback.fst _ _ ≫ m₁.cm.F) t (by
    rw [Category.assoc, m₁.cart.1.w]
    simp only [t, g, pullback.lift_fst_assoc, Category.assoc])
  have hw : w ≫ mT.cm.F = pullback.fst _ _ ≫ m₁.cm.F := mT.cart.1.lift_fst _ _ _
  have w₁ : w ≫ r₁ = pullback.fst _ _ := by
    rw [← cancel_mono m₁.cm.F, Category.assoc, hr₁, hw]
  have w₂ : w ≫ r₂ = pullback.snd _ _ := by
    rw [← cancel_mono m₂.cm.F, Category.assoc, hr₂, hw, pullback.condition]
  rw [← w₁, ← w₂]
  exact (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) h₃).trans (Category.assoc _ _ _).symm)
