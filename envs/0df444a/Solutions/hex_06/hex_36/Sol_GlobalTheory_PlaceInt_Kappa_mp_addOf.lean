-- Prove2me | solution 1 for GlobalTheory.PlaceInt.Kappa.mp_addOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:26:19.504922+00:00
-- url     : https://prove2.me/submissions/6f4df09b-bc4c-4310-86a1-9c73e7ca7a2f

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_PlaceInt_Kappa_toK_ev
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]
namespace GlobalTheory.PlaceInt.Kappa
theorem _root_.solution {n : ℕ} (F : Fin d → PS V 2 d) {x y : Pt V n d} (hx : GP x) (hy : GP y) :
    mp K (addOf F x y) = addOf (fun i => FB.toK K (F i)) (mp K x) (mp K y) := by
  funext i
  change FB.toK K (ev ![x, y] (F i)) = ev ![mp K x, mp K y] (FB.toK K (F i))
  rw [toK_ev K _ (pair_points_zero_constant hx hy)]
  congr 1
  funext j; fin_cases j <;> rfl
end GlobalTheory.PlaceInt.Kappa
