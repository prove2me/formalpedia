-- Prove2me | solution 1 for GlobalTheory.HeckePoint.mono_of_kTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:57:56.7874+00:00
-- url     : https://prove2.me/submissions/2fd5099e-f420-4b15-81d1-5b5e582a9840

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_05.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsPullCubicalOfIso
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HeckePoint
open TopologicalSpace
namespace GlobalTheory.HeckePoint
theorem _root_.solution {S : Scheme.{0}} {G' G : Over S} [GrpObj G'] [GrpObj G] (α : G' ⟶ G) [IsMonHom α]
    {L' : LB G'.left} {L : LB G.left} (hL' : L'.IsLB) (hL : L.IsLB) (h : LBIso L' (L.pull α.left))
    (hK : Out.KTriv G' L') : Mono α.left := by
  obtain ⟨w, hw⟩ := h
  have key : ∀ (R : Type) [CommRing R] (t : Sp R ⟶ S) (x : Over.mk t ⟶ G'), x ≫ α = 1 → x = 1 := by
    intro R _ t x hx
    refine hK R t x fun p => ⟨⊤, trivial, ?_⟩
    let φ' : Fin 2 → ((Over.mk t ⊗ G').left ⟶ G'.left) :=
      ![(lift (fst (Over.mk t) G' ≫ x) (snd (Over.mk t) G') ≫ μ[G']).left, (snd (Over.mk t) G').left]
    have e : φ' 0 ≫ α.left = φ' 1 ≫ α.left := by
      show (((fst (Over.mk t) G' ≫ x) * snd (Over.mk t) G') ≫ α).left = (snd (Over.mk t) G' ≫ α).left
      rw [MonObj.mul_comp, Category.assoc, hx, MonObj.comp_one, _root_.one_mul]
    obtain ⟨t₁, h₁, -⟩ := exists_gen hL (φ' := fun k => φ' k ≫ α.left) (ε' := ![1, -1]) (fun U _ k => by
      rw [Fin.prod_univ_two]; simp [e]) (LB.oneGen L (Y := (Over.mk t ⊗ G').left)) AbLaw.Cube.oneGen_isGen
    obtain ⟨t₂, h₂⟩ := exists_down ((isGen_iff w).1 hw) hL hL' t₁ h₁
    exact gen_chartPull (chartPullPull _ _ _ rfl) t₂ h₂
  refine ⟨fun {Z} f g hfg => ?_⟩
  refine Scheme.Cover.hom_ext Z.affineCover _ _ fun i => ?_
  have hs : g ≫ G'.hom = f ≫ G'.hom := by rw [← Over.w α, reassoc_of% hfg]
  let j : Spec (CommRingCat.of (Z.affineOpenCover.X i)) ⟶ Z := Z.affineCover.f i
  let x : Over.mk (j ≫ f ≫ G'.hom) ⟶ G' := Over.homMk (j ≫ f) (Category.assoc _ _ _)
  let y : Over.mk (j ≫ f ≫ G'.hom) ⟶ G' := Over.homMk (j ≫ g) (by rw [Category.assoc, hs]; rfl)
  have e : x ≫ α = y ≫ α := Over.OverMorphism.ext (by
    show (j ≫ f) ≫ _ = (j ≫ g) ≫ _
    rw [Category.assoc, hfg, Category.assoc])
  have := key _ _ (x * y⁻¹) (by rw [MonObj.mul_comp, GrpObj.inv_comp, e, mul_inv_cancel])
  exact congrArg (fun q => q.left) (mul_inv_eq_one.1 this)
end GlobalTheory.HeckePoint
