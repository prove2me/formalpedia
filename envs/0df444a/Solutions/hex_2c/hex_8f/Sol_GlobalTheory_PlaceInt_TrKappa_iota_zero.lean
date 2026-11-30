-- Prove2me | solution 1 for GlobalTheory.PlaceInt.TrKappa.iota_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:15.001131+00:00
-- url     : https://prove2.me/submissions/728dc8cd-1559-4e7e-a18f-5d0ac0a41166

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSymmetricTranslationUnitsEqKappaRatio
import Theorems.hex_fe.hex_e1.Thm_GlobalTheory_PlaceInt_TrKappa_IsExp_one
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_PlaceInt_TrKappa_IsExp_uniq
import Theorems.hex_64.hex_a5.Thm_GlobalTheory_PlaceInt_TrKappa_exp_iota
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6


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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.MatAct GlobalTheory.PlaceInt.Kappa
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.TrKappa
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O}
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]
variable {K}
variable {h : PS K 2 d} {w0 : O}
variable (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h)
include hi hh
namespace GlobalTheory.PlaceInt.TrKappa
theorem _root_.solution {jo : PS V 1 d} (hj : IsIota B K h w0 jo) {m : ℕ} : evS ![(0 : SP B m)] jo = 1 :=
  (exp_iota hh hj (x := 0) gp_zero₂).uniq hi IsExp.one (by rw [smul_zero, sub_self])
end GlobalTheory.PlaceInt.TrKappa
