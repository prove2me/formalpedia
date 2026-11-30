-- Prove2me | Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:54:45.273343+00:00
-- url     : https://prove2.me/theorems/0e7e8668-6c56-5958-9935-0c346deef38c
-- title:
--   Eval Theta Series Mul Quadratic Partials
-- statement:
--   Definitions and structural lemmas for Eval Theta Series Mul Quadratic Partials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalThetaSeriesMulQuadraticPartials.lean

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_3f.hex_bc.Thm_GlobalTheory_JetSer_IntTrans_expS_zero
import Theorems.hex_89.hex_e4.Thm_GlobalTheory_PlaceInt_ThetaInt_cc_gauge
import Theorems.hex_f4.hex_00.Thm_GlobalTheory_PlaceInt_ThetaInt_constantCoeff_baseChange_eq_zero
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_TransUnit_Sm_act_val
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_TransUnit_Sm_mul_val
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_TransUnit_evA_eq_ev
import Theorems.hex_36.hex_5f.Thm_GlobalTheory_TransUnit_smallPointsSubstitutionAlgHom_single_point
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add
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
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
namespace GlobalTheory.TransUnit.ThetaLaw
section Exp
variable (K : Type) [CommRing K] [Algebra ℚ K] (n d : ℕ)
def noConst : AddSubgroup (PS K n d) where
  carrier := {g | MvPowerSeries.constantCoeff g = 0}
  zero_mem' := map_zero _
  add_mem' := fun {f g} hf hg => by
    change MvPowerSeries.constantCoeff (f + g) = 0
    rw [map_add, hf, hg, add_zero]
  neg_mem' := fun {f} hf => by
    change MvPowerSeries.constantCoeff (-f) = 0
    rw [map_neg, hf, neg_zero]
def expU : Multiplicative (noConst K n d) →* (PS K n d)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => FB.expS K (g.toAdd : PS K n d)
      map_one' := expS_zero K
      map_mul' := fun f g => gt_expS_add _ _ f.toAdd.2 g.toAdd.2 }
end Exp
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
theorem smallFormalGroupPoints_mul_coe_eq_formalAdd (x y : Sm B n) (hx : GP x.1) (hy : GP y.1) : (x * y).1 = addOf B.G.F x.1 y.1 := by
  have hc : ∀ j i, MvPowerSeries.constantCoeff ((![x, y] j).1 i) = 0 := by
    intro j i
    fin_cases j
    · exact hx i
    · exact hy i
  have hv : (fun j => (![x, y] j).1) = ![x.1, y.1] := by
    funext j
    fin_cases j <;> rfl
  rw [Sm.mul_val]
  funext i
  have e := evA_eq_ev ![x, y] hc (B.G.F i)
  rw [smallPointsSubstitutionAlgHom_two_points, hv] at e
  exact e
theorem smallPointsRingAction_coe_eq_comp (o : O) (x : Sm B n) (hx : GP x.1) : (Sm.act B o x).1 = comp1 (B.A.act o) x.1 := by
  have hc : ∀ j i, MvPowerSeries.constantCoeff ((![x] j).1 i) = 0 := by
    intro j i
    fin_cases j
    exact hx i
  have hv : (fun j => (![x] j).1) = ![x.1] := by
    funext j
    fin_cases j
    rfl
  rw [Sm.act_val]
  funext i
  have e := evA_eq_ev ![x] hc (B.A.act o i)
  rw [smallPointsSubstitutionAlgHom_single_point, hv] at e
  exact e
theorem constantCoeff_act_eq_zero (o : O) (x : Sm B n) (hx : GP x.1) : GP (Sm.act B o x).1 := by
  rw [smallPointsRingAction_coe_eq_comp B o x hx]
  exact gp_comp1 _ _ (fun i => B.A.const o i) hx
variable (n) in

def zeroPts : Subgroup (Sm B n) where
  carrier := {x | GP x.1}
  one_mem' := gp_zero₂
  mul_mem' := fun {x y} hx hy => by
    change GP (x * y).1
    rw [smallFormalGroupPoints_mul_coe_eq_formalAdd B x y hx hy]
    exact gp_addOf _ B.G.const _ _ hx hy
  inv_mem' := fun {x} hx => constantCoeff_act_eq_zero B (-1) x hx
def act0 (o : O) : zeroPts B n →* zeroPts B n :=
  ((Sm.act B o).comp (zeroPts B n).subtype).codRestrict _ fun x => constantCoeff_act_eq_zero B o x.1 x.2
variable (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}
def negH (hh : B.IsCanonGauge K h) (a b : zeroPts B n) : Multiplicative (noConst K n d) :=
  Multiplicative.ofAdd (-⟨ev ![mp K a.1.1, mp K b.1.1] h,
    gt_const_ev _ (pair_points_zero_constant (constantCoeff_baseChange_eq_zero K a.2) (constantCoeff_baseChange_eq_zero K b.2)) _ (cc_gauge K B hh)⟩)
end GlobalTheory.TransUnit.ThetaLaw
namespace GlobalTheory.TransUnit
end GlobalTheory.TransUnit


