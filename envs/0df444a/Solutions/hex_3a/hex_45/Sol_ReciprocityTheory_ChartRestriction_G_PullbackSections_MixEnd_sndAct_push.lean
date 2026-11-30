-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd.sndAct_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:29.786305+00:00
-- url     : https://prove2.me/submissions/6e0e3ae6-7172-4c8e-93a7-8cf76e43f0fa

import Definitions.hex_01.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RigPMaps
import Definitions.hex_3d.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IsMixedOver
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_e6.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_MixEnd
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t' : SAB H S'} {t : SAB H S} {f : S' ⟶ S} (m : SABMap t' t f)
  {T : Over S'} {T₀ : Over S} (τ : T.left ⟶ T₀.left) (hτ : τ ≫ T₀.hom = T.hom ≫ f)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd
theorem _root_.solution (π : 𝓞 E) :
    (snd T t'.G ≫ t'.act.act π).left ≫ m.φ = (psiO m.cart τ hτ).left ≫ (snd T₀ t.G ≫ t.act.act π).left := by
  have h : psiO m.cart τ hτ ≫ snd T₀ t.G = pushPt m.cart.1.w (snd T t'.G) := by
    unfold psiO
    exact lift_snd _ _
  calc (snd T t'.G ≫ t'.act.act π).left ≫ m.φ
      = (snd T t'.G).left ≫ ((t'.act.act π).left ≫ m.cm.F) := by
        rw [Over.comp_left, Category.assoc]
        try rfl
    _ = ((snd T t'.G).left ≫ m.cm.F) ≫ (t.act.act π).left := by
        rw [m.act π, Category.assoc]
    _ = (pushPt m.cart.1.w (snd T t'.G)).left ≫ (t.act.act π).left := rfl
    _ = (psiO m.cart τ hτ).left ≫ (snd T₀ t.G ≫ t.act.act π).left := by
        rw [← h, Over.comp_left, Over.comp_left, Category.assoc]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MixEnd
