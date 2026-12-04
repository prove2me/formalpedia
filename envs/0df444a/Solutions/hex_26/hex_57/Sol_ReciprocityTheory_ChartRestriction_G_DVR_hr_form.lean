-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.hr_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:58:36.425769+00:00
-- url     : https://prove2.me/submissions/19852abc-85d2-488f-a953-357419647a46

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_27.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValuePf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Theorems.hex_5b.hex_90.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_neg__6e7b87155bed
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {D : DegData V (maximalIdeal V)}
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (oa : D.toPre.OAct O) (a : O) (k N : ℕ) (χ : D.toPre.X) :
    FormEq (Sum.elim ![𝟙 D.toPre.P.A.left, (oa.onB.act a).left]
        (fun m => (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left ≫
          rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a) m))
      (Sum.elim ![((k * N : ℕ) : ℤ), -(k : ℤ)] rosatiε)
      (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)) (pullε k N) := by
  intro U _ h
  set p : D.toPre.P.A ⟶ D.toPre.P.A := toUnit D.toPre.P.A ≫ D.toPre.c χ with hp
  set f := oa.onB.act (star a) with hf
  set g := oa.onB.act a with hg
  have hcl : SectionScalarValuation.cQ D.toPre D.toPre.P.A (star a • χ) = p ≫ f := by
    simp only [SectionScalarValuation.cQ, oa.c_lin, hp, hf, Category.assoc]
  have p₃ := SectionScalarValuation.prod_famB D.toPre (𝟙 _) (star a • χ) (k * N) h
  have p₄ := SectionScalarValuation.prod_famB D.toPre g χ k h
  have e₃ : ∀ i, Over.Hom.left (𝟙 D.toPre.P.A) ≫ D.toPre.famφB (star a • χ) i = D.toPre.famφB (star a • χ) i :=
    fun i => by simp
  simp only [e₃] at p₃
  rw [hcl, Over.id_left] at p₃
  have hcq : SectionScalarValuation.cQ D.toPre D.toPre.P.A χ = p := rfl
  rw [hcq] at p₄
  have i0 : (lift p (𝟙 D.toPre.P.A)).left ≫ (padd D.toPre.P.A (fst D.toPre.P.A D.toPre.P.A ≫ f) (snd _ _)).left =
      ((p ≫ f) * 𝟙 D.toPre.P.A).left := by
    rw [← Over.comp_left]; congr 1
    simp only [padd, comp_lift_assoc, lift_fst_assoc, lift_snd]; rfl
  have i1 : (lift p (𝟙 D.toPre.P.A)).left ≫ (fst D.toPre.P.A D.toPre.P.A ≫ f).left = (p ≫ f).left := by
    rw [← Over.comp_left, lift_fst_assoc]
  have i2 : (lift p (𝟙 D.toPre.P.A)).left ≫ (snd D.toPre.P.A D.toPre.P.A).left = 𝟙 D.toPre.P.A.left := by
    rw [← Over.comp_left, lift_snd, Over.id_left]
  have i3 : (lift p (𝟙 D.toPre.P.A)).left ≫ (padd D.toPre.P.A (fst D.toPre.P.A D.toPre.P.A) (snd _ _ ≫ g)).left =
      (p * g).left := by
    rw [← Over.comp_left]; congr 1
    simp only [padd, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp]; rfl
  have i4 : (lift p (𝟙 D.toPre.P.A)).left ≫ (fst D.toPre.P.A D.toPre.P.A).left = p.left := by
    rw [← Over.comp_left, lift_fst]
  have i5 : (lift p (𝟙 D.toPre.P.A)).left ≫ (snd D.toPre.P.A D.toPre.P.A ≫ g).left = g.left := by
    rw [← Over.comp_left, lift_snd_assoc, Category.id_comp]
  have q₁ : 𝟙 D.toPre.P.A * (p ≫ f) = (p ≫ f) * 𝟙 D.toPre.P.A := mul_comm _ _
  have q₂ : g * p = p * g := mul_comm _ _
  rw [q₁] at p₃
  rw [q₂] at p₄
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, pullε]
  rw [p₃, SectionScalarValuation.prod_neg' _ _ p₄]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, rosatiφ, rosatiε,
    Matrix.cons_val_one, Matrix.head_cons, i0, i1, i2, i3, i4, i5]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, ofMul_one]
  push_cast
  module
end ReciprocityTheory.ChartRestriction.G.DVR
