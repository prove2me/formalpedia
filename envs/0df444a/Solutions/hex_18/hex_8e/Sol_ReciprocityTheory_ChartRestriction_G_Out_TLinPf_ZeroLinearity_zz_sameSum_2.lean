-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity.zz_sameSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:43.684156+00:00
-- url     : https://prove2.me/submissions/c73fa413-6328-42d4-a70a-be17162f2712

import Definitions.hex_af.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_PairProp
import Definitions.hex_dd.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ResEqOfResEq
import Theorems.hex_08.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_0
import Theorems.hex_74.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_1
import Theorems.hex_41.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_2
import Theorems.hex_89.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_5
import Theorems.hex_e1.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_3
import Theorems.hex_28.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_zz_4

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
namespace ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity
theorem _root_.solution : LB.SameSum (Y := B.left) (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun k => (zz B).left ≫ rosatiφ B f g k) rosatiε := by
  intro ψ
  have h0 : (zz B).left ≫ (padd B (fst B B ≫ f) (snd B B)).left = f.left := by
    rw [← Over.comp_left, zz_0]
  have h1 : (zz B).left ≫ (fst B B ≫ f).left = f.left := by
    rw [← Over.comp_left, zz_1]
  have h2 : (zz B).left ≫ (snd B B).left = (toUnit B ≫ η[B]).left := by
    rw [← Over.comp_left, zz_2]
  have h3 : (zz B).left ≫ (padd B (fst B B) (snd B B ≫ g)).left = Over.Hom.left (𝟙 B) := by
    rw [← Over.comp_left, zz_3]
  have h4 : (zz B).left ≫ (fst B B).left = Over.Hom.left (𝟙 B) := by
    rw [← Over.comp_left, zz_4]
  have h5 : (zz B).left ≫ (snd B B ≫ g).left = (toUnit B ≫ η[B]).left := by
    rw [← Over.comp_left, zz_5]
  have e0 : (zz B).left ≫ rosatiφ B f g 0 = f.left := h0
  have e1 : (zz B).left ≫ rosatiφ B f g 1 = f.left := h1
  have e2 : (zz B).left ≫ rosatiφ B f g 2 = (toUnit B ≫ η[B]).left := h2
  have e3 : (zz B).left ≫ rosatiφ B f g 3 = Over.Hom.left (𝟙 B) := h3
  have e4 : (zz B).left ≫ rosatiφ B f g 4 = Over.Hom.left (𝟙 B) := h4
  have e5 : (zz B).left ≫ rosatiφ B f g 5 = (toUnit B ≫ η[B]).left := h5
  rw [Fin.sum_univ_six]
  beta_reduce
  erw [e0, e1, e2, e3, e4, e5]
  by_cases hf : Over.Hom.left f = ψ <;> by_cases hu : (toUnit B ≫ η[B]).left = ψ <;>
    by_cases hi : Over.Hom.left (𝟙 B) = ψ <;>
    first
    | (simp only [hf, hu, hi, eq_self_iff_true, ↓reduceIte]; simp [rosatiε]; done)
    | simp [hf, hu, hi, rosatiε]
end ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity
