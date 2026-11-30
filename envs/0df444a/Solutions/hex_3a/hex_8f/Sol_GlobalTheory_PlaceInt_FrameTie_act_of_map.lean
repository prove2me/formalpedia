-- Prove2me | solution 1 for GlobalTheory.PlaceInt.FrameTie.act_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:06:01.825143+00:00
-- url     : https://prove2.me/submissions/3ecdf6fd-7a52-46ef-a526-f87e9a56e845

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_c6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullback
import Definitions.hex_19.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChange
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FrameTieHolds
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.FrameTie
open GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PlaceInt.FrameTie
theorem _root_.solution {X0 : Scheme.{0}} (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (t' : SAB H (Sp S))
    (mp : SABMap t' t x0) {A : Type} [CommRing A] [Algebra S A] (x : overAt x0 A ⟶ t.G)
    (x' : overAt (𝟙 (Sp S)) A ⟶ t'.G) (hx : x'.left ≫ mp.φ = x.left) (a : 𝓞 E) (σ : A →ₐ[S] A)
    (h : x ≫ t.act.act a = Formalism.L2.Pj.homAt x0 σ ≫ x) :
    x' ≫ t'.act.act a = Formalism.L2.Pj.homAt (𝟙 (Sp S)) σ ≫ x' := by
  apply Over.OverMorphism.ext
  refine mp.cart.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
  have h' : x.left ≫ (t.act.act a).left = (Formalism.L2.Pj.homAt x0 σ).left ≫ x.left := congrArg (fun q => q.left) h
  have hx' : x'.left ≫ mp.cm.F = x.left := hx
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, mp.act a, ← Category.assoc, hx']
  exact h'
end GlobalTheory.PlaceInt.FrameTie
