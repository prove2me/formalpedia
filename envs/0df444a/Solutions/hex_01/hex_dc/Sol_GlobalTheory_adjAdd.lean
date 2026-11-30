-- Prove2me | solution 1 for GlobalTheory.adjAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:32.66327+00:00
-- url     : https://prove2.me/submissions/f2fd8153-71c0-4221-bc5c-28415dec1d07

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GrpPullbackSquareProductLift
import Theorems.hex_7d.hex_4d.Thm_GlobalTheory_grpPullback_square_product_lift
import Theorems.hex_77.hex_aa.Thm_GlobalTheory_grpPullback_prod_firstLaw_pow
import Theorems.hex_55.hex_2e.Thm_GlobalTheory_grpPullback_prod_secondLaw_pow
import Theorems.hex_8c.hex_84.Thm_GlobalTheory_adjCompare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {σ : S' ⟶ S} {φ : G'.left ⟶ G.left} (gp : IsGrpPullback G' G σ φ)
namespace GlobalTheory
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme G') {P : LB (G ⊗ G).left} (β : IsBiext G P)
    {φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left} (sq : IsSquare φ φ₂) (f f' : G' ⟶ G') [IsMonHom f] [IsMonHom f']
    (t : LB.Gen (LB.LinComb P (K := Fin 2) ![(lift (fst G' G' ≫ f) (snd G' G')).left ≫ φ₂,
      (lift (fst G' G') (snd G' G' ≫ f')).left ≫ φ₂] ![1, -1])) (ht : t.IsGen)
    {T : Over S'} (x x' y : T ⟶ G') {z : T.left} {J} (hJ : Good P z J) :
    val β.law1 (adjPair3 gp x x' (y ≫ f')) z J * (val t (lift (x * x') y).left z J *
        val t (lift (1 : T ⟶ G') (1 : T ⟶ G')).left z J) =
      val β.law1 (adjPair3 gp (x ≫ f) (x' ≫ f) y) z J * (val t (lift x y).left z J * val t (lift x' y).left z J) ∧
    val β.law2 (adjPair3 gp y (x ≫ f') (x' ≫ f')) z J * (val t (lift y (x * x')).left z J *
        val t (lift (1 : T ⟶ G') (1 : T ⟶ G')).left z J) =
      val β.law2 (adjPair3 gp (y ≫ f) x x') z J * (val t (lift y x).left z J * val t (lift y x').left z J) := by
  let p₀ := x3 G' 0
  let p₁ := x3 G' 1
  let p₂ := x3 G' 2
  let e : 𝟙_ (Over S') ⟶ G3 G' := lift 1 (lift 1 1)
  have e₀ : e ≫ p₀ = 1 := by simp [e, p₀, x3]
  have e₁ : e ≫ p₁ = 1 := by simp [e, p₁, x3]
  have e₂ : e ≫ p₂ = 1 := by simp [e, p₂, x3]
  have o₁ : e ≫ (p₀ * p₁) = 1 := (MonObj.comp_mul _ _ _).trans (by rw [e₀, e₁, _root_.mul_one])
  have of : ∀ q : G3 G' ⟶ G', e ≫ q = 1 → e ≫ q ≫ f = 1 := fun q hq => by rw [← Category.assoc, hq, MonObj.one_comp]
  have of' : ∀ q : G3 G' ⟶ G', e ≫ q = 1 → e ≫ q ≫ f' = 1 := fun q hq => by rw [← Category.assoc, hq, MonObj.one_comp]
  let ρ : T ⟶ G3 G' := lift x (lift x' y)
  have r₀ : ρ ≫ p₀ = x := by simp [ρ, p₀, x3]
  have r₁ : ρ ≫ p₁ = x' := by simp [ρ, p₁, x3]
  have r₂ : ρ ≫ p₂ = y := by simp [ρ, p₂, x3]
  have s₁ : ρ ≫ (p₀ * p₁) = x * x' := (MonObj.comp_mul _ _ _).trans (by rw [r₀, r₁])
  constructor
  · have := adjCompare gp hG hA β.isLB t ht β.law1 β.isGen1 (p₀ * p₁) p₂ p₀ p₂ p₁ p₂ p₀ p₁ (p₂ ≫ f') (p₀ ≫ f) (p₁ ≫ f) p₂
      (fun V _ k => by
        rw [grpPullback_prod_firstLaw_pow, grpPullback_prod_firstLaw_pow, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq,
          MonObj.one_comp, MonObj.one_comp, MonObj.mul_comp]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨o₁, e₂, e₀, e₂, e₁, e₂, e₀, e₁, of' _ e₂, of _ e₀, of _ e₁, e₂⟩) ρ hJ
    rwa [s₁, ← Category.assoc ρ p₂, ← Category.assoc ρ p₀, ← Category.assoc ρ p₁, r₀, r₁, r₂] at this
  · have := adjCompare gp hG hA β.isLB t ht β.law2 β.isGen2 p₂ (p₀ * p₁) p₂ p₀ p₂ p₁ p₂ (p₀ ≫ f') (p₁ ≫ f') (p₂ ≫ f) p₀ p₁
      (fun V _ k => by
        rw [grpPullback_prod_secondLaw_pow, grpPullback_prod_secondLaw_pow, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq, grpPullback_square_product_lift gp sq,
          MonObj.one_comp, MonObj.one_comp, MonObj.mul_comp]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨e₂, o₁, e₂, e₀, e₂, e₁, e₂, of' _ e₀, of' _ e₁, of _ e₂, e₀, e₁⟩) ρ hJ
    rwa [s₁, ← Category.assoc ρ p₂, ← Category.assoc ρ p₀, ← Category.assoc ρ p₁, r₀, r₁, r₂] at this
end GlobalTheory
