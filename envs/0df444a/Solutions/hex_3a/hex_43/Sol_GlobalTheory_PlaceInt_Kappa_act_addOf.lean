-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.act_addOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:43:54.665306+00:00
-- url     : https://prove2.me/submissions/2121c395-25db-49fd-869f-36f2320cf5f7

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_PlaceInt_Kappa_constantCoeff_act_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_98.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_addOf
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Kappa
variable {V : Type} [CommRing V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d)
variable {B K h}
variable (B)
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution (a : O) {n : ℕ} {x y : Pt V n d} (hx : GP x) (hy : GP y) :
    comp1 (B.A.act a) (addOf B.G.F x y) = addOf B.G.F (comp1 (B.A.act a) x) (comp1 (B.A.act a) y) := by
  have p0 : GP (pt V (n := 2) d 0) := gp_pt 0
  have p1 : GP (pt V (n := 2) d 1) := gp_pt 1
  have hA := pair_points_zero_constant hx hy
  have := congrArg (evP ![x, y]) (B.A.hom a)
  rw [evP_comp1 _ hA _ _ (gp_addOf _ B.G.const _ _ p0 p1), evP_addOf _ hA _ _ _ p0 p1,
    evP_addOf _ hA _ _ _ (gp_comp1 _ _ (constantCoeff_act_eq_zero B a) p0) (gp_comp1 _ _ (constantCoeff_act_eq_zero B a) p1),
    evP_comp1 _ hA _ _ p0, evP_comp1 _ hA _ _ p1, evP_pt _ hA, evP_pt _ hA] at this
  exact this
end GlobalTheory.PlaceInt.Kappa
