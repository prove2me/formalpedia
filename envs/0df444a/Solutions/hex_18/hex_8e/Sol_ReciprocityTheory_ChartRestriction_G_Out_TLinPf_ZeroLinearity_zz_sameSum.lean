-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity.zz_sameSum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:29:46.167165+00:00
-- url     : https://prove2.me/submissions/39e6f8ca-e4ec-4ede-8ee7-6c84fb31de18

import Definitions.hex_af.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_PairProp
import Definitions.hex_dd.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ResEqOfResEq
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.TLinPf
open Semi
open ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity
variable {S : Scheme.{0}} (B : Over S) [GrpObj B] [IsCommMonObj B] (f g : B ⟶ B) [IsMonHom g]
theorem _root_.solution : LB.SameSum (Y := B.left) (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun k => (zz B).left ≫ rosatiφ B f g k) rosatiε  := by
  have h0 : zz B ≫ padd B (fst B B ≫ f) (snd B B) = f := by
    simp only [padd, zz, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, Category.assoc, lift_fst]
    rw [← Hom.mul_def, ← Hom.one_def, _root_.mul_one]
  have h1 : zz B ≫ (fst B B ≫ f) = f := by
    rw [zz, lift_fst_assoc, Category.id_comp]
  have h2 : zz B ≫ snd B B = toUnit B ≫ η[B] := by
    rw [zz, lift_snd]
  have h3 : zz B ≫ padd B (fst B B) (snd B B ≫ g) = 𝟙 B := by
    simp only [padd, zz, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.id_comp, Category.assoc, lift_fst, lift_snd_assoc]
    rw [IsMonHom.one_hom, ← Hom.mul_def, ← Hom.one_def, _root_.mul_one]
  have h4 : zz B ≫ fst B B = 𝟙 B := by
    rw [zz, lift_fst]
  have h5 : zz B ≫ snd B B ≫ g = toUnit B ≫ η[B] := by
    rw [zz, lift_snd_assoc, Category.assoc, IsMonHom.one_hom]
  intro ψ
  classical
  suffices key : (∑ k : Fin 6, if (zz B).left ≫ rosatiφ B f g k = ψ then rosatiε k else 0) = 0 by
    simpa using key.symm
  rw [Fin.sum_univ_six]
  have e0 : (zz B).left ≫ rosatiφ B f g 0 = f.left := by
    show (zz B).left ≫ (padd B (fst B B ≫ f) (snd B B)).left = f.left
    rw [← Over.comp_left, h0]
  have e1 : (zz B).left ≫ rosatiφ B f g 1 = f.left := by
    show (zz B).left ≫ (fst B B ≫ f).left = f.left
    rw [← Over.comp_left, h1]
  have e2 : (zz B).left ≫ rosatiφ B f g 2 = (toUnit B ≫ η[B]).left := by
    show (zz B).left ≫ (snd B B).left = (toUnit B ≫ η[B]).left
    rw [← Over.comp_left, h2]
  have e3 : (zz B).left ≫ rosatiφ B f g 3 = (𝟙 B : B ⟶ B).left := by
    show (zz B).left ≫ (padd B (fst B B) (snd B B ≫ g)).left = (𝟙 B : B ⟶ B).left
    rw [← Over.comp_left, h3]
  have e4 : (zz B).left ≫ rosatiφ B f g 4 = (𝟙 B : B ⟶ B).left := by
    show (zz B).left ≫ (fst B B).left = (𝟙 B : B ⟶ B).left
    rw [← Over.comp_left, h4]
  have e5 : (zz B).left ≫ rosatiφ B f g 5 = (toUnit B ≫ η[B]).left := by
    show (zz B).left ≫ (snd B B ≫ g).left = (toUnit B ≫ η[B]).left
    rw [← Over.comp_left, h5]
  simp only [e0, e1, e2, e3, e4, e5]
  generalize Over.Hom.left f = fl
  generalize Over.Hom.left (toUnit B ≫ η[B]) = u
  generalize Over.Hom.left (𝟙 B : B ⟶ B) = i
  by_cases a : fl = ψ <;> by_cases b : u = ψ <;> by_cases c : i = ψ <;>
    simp [rosatiε, a, b, c]

