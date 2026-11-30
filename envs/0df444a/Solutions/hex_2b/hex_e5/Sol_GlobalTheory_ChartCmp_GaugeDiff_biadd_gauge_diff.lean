-- Prove2me | solution 1 for GlobalTheory.ChartCmp.GaugeDiff.biadd_gauge_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:18:11.121836+00:00
-- url     : https://prove2.me/submissions/26cfebc0-7658-485b-afb5-68d2160af7f9

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_01.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqFormalExpIffAndExistsLog
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalChartJetRelUnitOneOnAxes
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonicalGaugeDifferenceBiadditiveJet
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_ChartCmp_GaugeDiff_map_ev2
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_ChartCmp_GaugeDiff_map_ev3
import Theorems.hex_6a.hex_81.Thm_GlobalTheory_ChartCmp_GaugeDiff_constantCoeff_mapPt_eq_zero
import Theorems.hex_5c.hex_94.Thm_GlobalTheory_ChartCmp_GaugeDiff_mapPt_pt
import Theorems.hex_24.hex_a4.Thm_GlobalTheory_ChartCmp_GaugeDiff_mapPt_zero
import Theorems.hex_75.hex_2e.Thm_GlobalTheory_ChartCmp_GaugeDiff_mapPt_comp1
import Theorems.hex_0a.hex_d6.Thm_GlobalTheory_ChartCmp_GaugeDiff_mapPt_addOf
import Theorems.hex_55.hex_51.Thm_GlobalTheory_ChartCmp_GaugeDiff_jeq_map
import Theorems.hex_0d.hex_0a.Thm_GlobalTheory_ChartCmp_GaugeDiff_jeq_of_sub
import Theorems.hex_c9.hex_8e.Thm_P2M_GlobalTheory_ChartCmp_GaugeDiff_jeq_of_sub__dd57f7a2ce20
import Theorems.hex_33.hex_16.Thm_GlobalTheory_ChartCmp_GaugeDiff_coordinateChange_comp1_transported_addOf
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_ChartCmp_GaugeDiff_coordinateChange_comp1_intertwines_action
import Theorems.hex_c2.hex_33.Thm_GlobalTheory_ChartCmp_GaugeDiff_germEv_germEv_two_points
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_ChartCmp_GaugeDiff_ev_diff
import Theorems.hex_32.hex_60.Thm_GlobalTheory_ChartCmp_GaugeDiff_expS_zero
import Theorems.hex_bf.hex_c3.Thm_GlobalTheory_ChartCmp_GaugeDiff_jeq_log
import Theorems.hex_f5.hex_9a.Thm_GlobalTheory_ChartCmp_jRel_axes
import Theorems.hex_da.hex_ca.Thm_GlobalTheory_ChartCmp_jeq_expS_iff_and_exists_log
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_98.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_addOf
import Theorems.hex_62.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_comp1
import Theorems.hex_f3.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_pt
import Theorems.hex_f1.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_evP_zero
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right
import Theorems.hex_a2.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_zero
import Theorems.hex_55.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_06.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_add
import Theorems.hex_87.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_expS
import Theorems.hex_fa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_sub
import Theorems.hex_1b.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_ev_zero
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add
import Theorems.hex_85.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_pair_points_zero_constant
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_triple_points_zero_constant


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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (transF IsInvPair)
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open MvPowerSeries
open GlobalTheory GlobalTheory.ChartCmp GlobalTheory.ChartCmp.GaugeDiff
namespace GlobalTheory.ChartCmp.GaugeDiff
theorem _root_.solution (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (m : ℕ)
    (B B' : FB R d O) (φ φi : Pt R 1 d) (ε : PS R 2 d) (J : JRel m B B' φ φi ε)
    (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (h h' lam : PS k 2 d)
    (hh : B.IsCanonGauge k h) (hh' : B'.IsCanonGauge k h') (hlam0 : MvPowerSeries.constantCoeff lam = 0)
    (hε : FB.expS k lam = FB.toK k ε) :
    Biadd m B' k (h' - ev (n := 2) ![comp1 (fun i => FB.toK k (φ i)) (pt k (n := 2) d 0),
      comp1 (fun i => FB.toK k (φ i)) (pt k (n := 2) d 1)] h - lam) := by
  set β := algebraMap R k with hβ
  change Biadd m B' k (h' - ev (n := 2) ![comp1 (mapPt β φ) (pt k (n := 2) d 0),
      comp1 (mapPt β φ) (pt k (n := 2) d 1)] h - lam)
  have hε' : MvPowerSeries.map β ε = FB.expS k lam := hε.symm
  have hφ : GP φ := J.inv.1
  have hψ : GP (mapPt β φ) := constantCoeff_mapPt_eq_zero β φ hφ
  have fk : B.FK k = mapPt β B.G.F := rfl
  have fk' : B'.FK k = mapPt β B'.G.F := rfl
  have ak : ∀ a, B.actK k a = mapPt β (B.A.act a) := fun a => rfl
  have ak' : ∀ a, B'.actK k a = mapPt β (B'.A.act a) := fun a => rfl
  have hF : GP B.G.F := B.G.const
  have hF' : GP B'.G.F := B'.G.const
  have hFk := constantCoeff_mapPt_eq_zero β _ hF
  have hFk' := constantCoeff_mapPt_eq_zero β _ hF'
  have hr : ∀ {n : ℕ} (j : Fin n), GP (pt R (n := n) d j) := fun j => gp_pt j
  have hp : ∀ {n : ℕ} (j : Fin n), GP (pt k (n := n) d j) := fun j => gp_pt j
  have hcr : ∀ {n : ℕ} (a : Pt R n d), GP a → GP (comp1 φ a) := fun a ha => gp_comp1 φ a hφ ha
  have hc : ∀ {n : ℕ} (a : Pt k n d), GP a → GP (comp1 (mapPt β φ) a) := fun a ha => gp_comp1 _ a hψ ha
  have hz0 : ∀ {n : ℕ}, GP (0 : Pt k n d) := gp_zero₂
  have hh0 : constantCoeff h = 0 := by
    have := congrArg constantCoeff hh.ax0
    rwa [gt_const_ev_eq _ (pair_points_zero_constant hz0 (hp 0)), map_zero] at this
  have hh0' : constantCoeff h' = 0 := by
    have := congrArg constantCoeff hh'.ax0
    rwa [gt_const_ev_eq _ (pair_points_zero_constant hz0 (hp 0)), map_zero] at this
  have cW : ∀ {n : ℕ} (a b : Pt k n d), GP a → GP b → ∀ f : PS k 2 d, constantCoeff f = 0 →
      constantCoeff (ev ![a, b] f) = 0 := fun a b ha hb f hf => gt_const_ev _ (pair_points_zero_constant ha hb) f hf
  have Gl : ∀ i j : Fin 3, comp1 (mapPt β φ) (addOf (mapPt β B'.G.F) (pt k d i) (pt k d j)) =
      addOf (mapPt β B.G.F) (comp1 (mapPt β φ) (pt k d i)) (comp1 (mapPt β φ) (pt k d j)) := by
    intro i j
    have := congrArg (mapPt β) (coordinateChange_comp1_transported_addOf J.inv B.G.F B'.G.F hF J.law (pt R d i) (pt R d j) (hr i) (hr j))
    rwa [mapPt_comp1 β _ _ (gp_addOf _ hF' _ _ (hr i) (hr j)), mapPt_addOf β _ _ _ (hr i) (hr j),
      mapPt_addOf β _ _ _ (hcr _ (hr i)) (hcr _ (hr j)), mapPt_comp1 β _ _ (hr i), mapPt_comp1 β _ _ (hr j),
      mapPt_pt, mapPt_pt] at this
  have Ha : ∀ (a : O) (i : Fin 2), comp1 (mapPt β φ) (comp1 (mapPt β (B'.A.act a)) (pt k d i)) =
      comp1 (mapPt β (B.A.act a)) (comp1 (mapPt β φ) (pt k d i)) := by
    intro a i
    have := congrArg (mapPt β) (coordinateChange_comp1_intertwines_action J.inv (B.A.act a) (B'.A.act a) (B.A.const a) (J.act a) (pt R d i) (hr i))
    rwa [mapPt_comp1 β _ _ (gp_comp1 _ _ (B'.A.const a) (hr i)), mapPt_comp1 β _ _ (hr i),
      mapPt_comp1 β _ _ (hcr _ (hr i)), mapPt_comp1 β _ _ (hr i), mapPt_pt] at this
  obtain ⟨-, hx0, hx1⟩ := GlobalTheory.ChartCmp.jRel_axes R d O m B B' φ φi ε J
  refine ⟨?ax0, ?ax1, ?ph1, ?ph2, ?sy, ?ad⟩
  · have e := jeq_map β hx0
    rw [map_ev2 β _ _ gp_zero₂ (hr 0), mapPt_zero, mapPt_pt, hε', map_one,
      gt_ev_expS _ (pair_points_zero_constant hz0 (hp 0)) _ hlam0, ← expS_zero] at e
    have e' := ((GlobalTheory.ChartCmp.jeq_expS_iff_and_exists_log k 1 d m).1 _ _ (cW _ _ hz0 (hp 0) _ hlam0) (map_zero _)).2 e
    have t := congrArg (ev ![mapPt β φ]) hh.ax0
    rw [germEv_germEv_two_points _ (single_point_zero_constant hψ) _ _ hz0 (hp 0), evP_zero _ (single_point_zero_constant hψ),
      evP_pt _ (single_point_zero_constant hψ), gt_ev_zero _ (single_point_zero_constant hψ)] at t
    rw [ev_diff _ hψ _ _ _ _ _ hz0 (hp 0), hh'.ax0, gt_comp1_zero _ hψ, gt_comp1_pt_right]
    refine jeq_of_sub' e' ?_
    erw [t]
    ring
  · have e := jeq_map β hx1
    rw [map_ev2 β _ _ (hr 0) gp_zero₂, mapPt_zero, mapPt_pt, hε', map_one,
      gt_ev_expS _ (pair_points_zero_constant (hp 0) hz0) _ hlam0, ← expS_zero] at e
    have e' := ((GlobalTheory.ChartCmp.jeq_expS_iff_and_exists_log k 1 d m).1 _ _ (cW _ _ (hp 0) hz0 _ hlam0) (map_zero _)).2 e
    have t := congrArg (ev ![mapPt β φ]) hh.ax1
    rw [germEv_germEv_two_points _ (single_point_zero_constant hψ) _ _ (hp 0) hz0, evP_zero _ (single_point_zero_constant hψ),
      evP_pt _ (single_point_zero_constant hψ), gt_ev_zero _ (single_point_zero_constant hψ)] at t
    rw [ev_diff _ hψ _ _ _ _ _ (hp 0) hz0, hh'.ax1, gt_comp1_zero _ hψ, gt_comp1_pt_right]
    refine jeq_of_sub' e' ?_
    erw [t]
    ring
  · have hq0 := hp (n := 3) 0
    have hq1 := hp (n := 3) 1
    have hq2 := hp (n := 3) 2
    have hV := triple_points_zero_constant (hc _ hq0) (hc _ hq1) (hc _ hq2)
    have hA := gp_addOf _ hFk _ _ hq0 hq1
    have hA' := gp_addOf _ hFk' _ _ hq0 hq1
    have hA'' := gp_addOf _ hFk _ _ (hc _ hq0) (hc _ hq1)
    have e1 : MvPowerSeries.map β B.ph1 = _ := hh.ph1
    have e2 : MvPowerSeries.map β B'.ph1 = _ := hh'.ph1
    rw [fk] at e1
    rw [fk'] at e2
    have e := jeq_map β J.ph1
    rw [map_mul, map_mul, map_mul, map_ev2 β _ _ (gp_addOf _ hF' _ _ (hr 0) (hr 1)) (hr 2),
      map_ev2 β _ _ (hr 0) (hr 2), map_ev2 β _ _ (hr 1) (hr 2),
      map_ev3 β _ _ _ (hcr _ (hr 0)) (hcr _ (hr 1)) (hcr _ (hr 2)), mapPt_addOf β _ _ _ (hr 0) (hr 1),
      mapPt_comp1 β _ _ (hr 0), mapPt_comp1 β _ _ (hr 1), mapPt_comp1 β _ _ (hr 2), mapPt_pt, mapPt_pt, mapPt_pt,
      hε', e1, e2, gt_ev_expS _ (pair_points_zero_constant hA' hq2) _ hlam0, gt_ev_expS _ (pair_points_zero_constant hq0 hq2) _ hlam0,
      gt_ev_expS _ (pair_points_zero_constant hq1 hq2) _ hlam0, ← gt_expS_add _ _ (cW _ _ hq0 hq2 _ hlam0) (cW _ _ hq1 hq2 _ hlam0),
      gt_ev_expS _ hV _ (by simp [cW _ _ hq0 hq2 _ hh0, cW _ _ hq1 hq2 _ hh0, cW _ _ hA hq2 _ hh0]),
      gt_ev_sub _ hV, gt_ev_add _ hV, germEv_germEv_two_points _ hV _ _ hq0 hq2, germEv_germEv_two_points _ hV _ _ hq1 hq2, germEv_germEv_two_points _ hV _ _ hA hq2,
      evP_addOf _ hV _ _ _ hq0 hq1, evP_pt _ hV, evP_pt _ hV, evP_pt _ hV] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at e
    have e' := jeq_log
      (by simp [cW _ _ hq0 hq2 _ hh0', cW _ _ hq1 hq2 _ hh0', cW _ _ hA' hq2 _ hh0'])
      (cW _ _ hA' hq2 _ hlam0)
      (by simp [cW _ _ (hc _ hq0) (hc _ hq2) _ hh0, cW _ _ (hc _ hq1) (hc _ hq2) _ hh0,
        cW _ _ hA'' (hc _ hq2) _ hh0])
      (by simp [cW _ _ hq0 hq2 _ hlam0, cW _ _ hq1 hq2 _ hlam0]) e
    rw [fk', ev_diff _ hψ _ _ _ _ _ hA' hq2, ev_diff _ hψ _ _ _ _ _ hq0 hq2, ev_diff _ hψ _ _ _ _ _ hq1 hq2, Gl]
    refine jeq_of_sub' e' ?_
    ring
  · have hq0 := hp (n := 3) 0
    have hq1 := hp (n := 3) 1
    have hq2 := hp (n := 3) 2
    have hV := triple_points_zero_constant (hc _ hq0) (hc _ hq1) (hc _ hq2)
    have hA := gp_addOf _ hFk _ _ hq1 hq2
    have hA' := gp_addOf _ hFk' _ _ hq1 hq2
    have hA'' := gp_addOf _ hFk _ _ (hc _ hq1) (hc _ hq2)
    have e1 : MvPowerSeries.map β B.ph2 = _ := hh.ph2
    have e2 : MvPowerSeries.map β B'.ph2 = _ := hh'.ph2
    rw [fk] at e1
    rw [fk'] at e2
    have e := jeq_map β J.ph2
    rw [map_mul, map_mul, map_mul, map_ev2 β _ _ (hr 0) (gp_addOf _ hF' _ _ (hr 1) (hr 2)),
      map_ev2 β _ _ (hr 0) (hr 1), map_ev2 β _ _ (hr 0) (hr 2),
      map_ev3 β _ _ _ (hcr _ (hr 0)) (hcr _ (hr 1)) (hcr _ (hr 2)), mapPt_addOf β _ _ _ (hr 1) (hr 2),
      mapPt_comp1 β _ _ (hr 0), mapPt_comp1 β _ _ (hr 1), mapPt_comp1 β _ _ (hr 2), mapPt_pt, mapPt_pt, mapPt_pt,
      hε', e1, e2, gt_ev_expS _ (pair_points_zero_constant hq0 hA') _ hlam0, gt_ev_expS _ (pair_points_zero_constant hq0 hq1) _ hlam0,
      gt_ev_expS _ (pair_points_zero_constant hq0 hq2) _ hlam0, ← gt_expS_add _ _ (cW _ _ hq0 hq1 _ hlam0) (cW _ _ hq0 hq2 _ hlam0),
      gt_ev_expS _ hV _ (by simp [cW _ _ hq0 hq1 _ hh0, cW _ _ hq0 hq2 _ hh0, cW _ _ hq0 hA _ hh0]),
      gt_ev_sub _ hV, gt_ev_add _ hV, germEv_germEv_two_points _ hV _ _ hq0 hq1, germEv_germEv_two_points _ hV _ _ hq0 hq2, germEv_germEv_two_points _ hV _ _ hq0 hA,
      evP_addOf _ hV _ _ _ hq1 hq2, evP_pt _ hV, evP_pt _ hV, evP_pt _ hV] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at e
    have e' := jeq_log
      (by simp [cW _ _ hq0 hq1 _ hh0', cW _ _ hq0 hq2 _ hh0', cW _ _ hq0 hA' _ hh0'])
      (cW _ _ hq0 hA' _ hlam0)
      (by simp [cW _ _ (hc _ hq0) (hc _ hq1) _ hh0, cW _ _ (hc _ hq0) (hc _ hq2) _ hh0,
        cW _ _ (hc _ hq0) hA'' _ hh0])
      (by simp [cW _ _ hq0 hq1 _ hlam0, cW _ _ hq0 hq2 _ hlam0]) e
    rw [fk', ev_diff _ hψ _ _ _ _ _ hq0 hA', ev_diff _ hψ _ _ _ _ _ hq0 hq1, ev_diff _ hψ _ _ _ _ _ hq0 hq2, Gl]
    refine jeq_of_sub' e' ?_
    ring
  · have hq0 := hp (n := 2) 0
    have hq1 := hp (n := 2) 1
    have hV := pair_points_zero_constant (hc _ hq0) (hc _ hq1)
    have e1 : MvPowerSeries.map β B.sy = _ := hh.sy
    have e2 : MvPowerSeries.map β B'.sy = _ := hh'.sy
    have e := jeq_map β J.sy
    rw [map_mul, map_mul, map_ev2 β _ _ (hr 1) (hr 0), map_ev2 β _ _ (hcr _ (hr 0)) (hcr _ (hr 1)),
      mapPt_comp1 β _ _ (hr 0), mapPt_comp1 β _ _ (hr 1), mapPt_pt, mapPt_pt,
      hε', e1, e2, gt_ev_expS _ (pair_points_zero_constant hq1 hq0) _ hlam0,
      gt_ev_expS _ hV _ (by simp [cW _ _ hq1 hq0 _ hh0, hh0]),
      gt_ev_sub _ hV, germEv_germEv_two_points _ hV _ _ hq1 hq0, evP_pt _ hV, evP_pt _ hV] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    have e' := jeq_log
      (by simp [cW _ _ hq1 hq0 _ hh0', hh0']) hlam0
      (by simp [cW _ _ (hc _ hq0) (hc _ hq1) _ hh0, cW _ _ (hc _ hq1) (hc _ hq0) _ hh0])
      (cW _ _ hq1 hq0 _ hlam0) e
    rw [ev_diff _ hψ _ _ _ _ _ hq1 hq0]
    refine jeq_of_sub e' ?_
    ring
  · intro a
    have hq0 := hp (n := 2) 0
    have hq1 := hp (n := 2) 1
    have hV := pair_points_zero_constant (hc _ hq0) (hc _ hq1)
    have hB'a : GP (B'.A.act a) := B'.A.const a
    have hB's : GP (B'.A.act (star a)) := B'.A.const (star a)
    have hBa := constantCoeff_mapPt_eq_zero β _ (show GP (B.A.act a) from B.A.const a)
    have hBs := constantCoeff_mapPt_eq_zero β _ (show GP (B.A.act (star a)) from B.A.const (star a))
    have hx0 := gp_comp1 _ _ (constantCoeff_mapPt_eq_zero β _ hB'a) hq0
    have hx1 := gp_comp1 _ _ (constantCoeff_mapPt_eq_zero β _ hB's) hq1
    have hy0 := gp_comp1 _ _ hBa hq0
    have hy1 := gp_comp1 _ _ hBs hq1
    have hw0 := gp_comp1 _ _ hBa (hc _ hq0)
    have hw1 := gp_comp1 _ _ hBs (hc _ hq1)
    have e1 : MvPowerSeries.map β (B.ad a) = _ := hh.ad a
    have e2 : MvPowerSeries.map β (B'.ad a) = _ := hh'.ad a
    rw [ak, ak] at e1
    rw [ak', ak'] at e2
    have e := jeq_map β (J.ad a)
    rw [map_mul, map_mul, map_ev2 β _ _ (hr 0) (gp_comp1 _ _ hB's (hr 1)),
      map_ev2 β _ _ (gp_comp1 _ _ hB'a (hr 0)) (hr 1), map_ev2 β _ _ (hcr _ (hr 0)) (hcr _ (hr 1)),
      mapPt_comp1 β φ _ (hr 0), mapPt_comp1 β φ _ (hr 1), mapPt_comp1 β _ _ (hr 0), mapPt_comp1 β _ _ (hr 1),
      mapPt_pt, mapPt_pt,
      hε', e1, e2, gt_ev_expS _ (pair_points_zero_constant hq0 hx1) _ hlam0, gt_ev_expS _ (pair_points_zero_constant hx0 hq1) _ hlam0,
      gt_ev_expS _ hV _ (by simp [cW _ _ hy0 hq1 _ hh0, cW _ _ hq0 hy1 _ hh0]),
      gt_ev_sub _ hV, germEv_germEv_two_points _ hV _ _ hy0 hq1, germEv_germEv_two_points _ hV _ _ hq0 hy1, evP_comp1 _ hV _ _ hq0,
      evP_comp1 _ hV _ _ hq1, evP_pt _ hV, evP_pt _ hV] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    have e' := jeq_log
      (by simp [cW _ _ hx0 hq1 _ hh0', cW _ _ hq0 hx1 _ hh0']) (cW _ _ hq0 hx1 _ hlam0)
      (by simp [cW _ _ hw0 (hc _ hq1) _ hh0, cW _ _ (hc _ hq0) hw1 _ hh0])
      (cW _ _ hx0 hq1 _ hlam0) e
    rw [ak', ak', ev_diff _ hψ _ _ _ _ _ hx0 hq1, ev_diff _ hψ _ _ _ _ _ hq0 hx1, Ha, Ha]
    refine jeq_of_sub e' ?_
    ring
end GlobalTheory.ChartCmp.GaugeDiff
