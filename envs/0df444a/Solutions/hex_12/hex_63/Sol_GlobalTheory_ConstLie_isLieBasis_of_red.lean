-- Prove2me | solution 1 for GlobalTheory.ConstLie.isLieBasis_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:51:57.834522+00:00
-- url     : https://prove2.me/submissions/fb164b72-d6a5-4f3a-9925-66df83bd53cc

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_3b.hex_1c.Thm_GlobalTheory_ConstLie_exists_bar
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_30.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_of_basis
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_sum_single
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
import Theorems.hex_6e.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart hiding spMap spMap_comp
variable {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.ConstLie
theorem _root_.solution [IsLocalRing R] [Smooth G.hom] [IsLocalHom f] {n : ℕ} {w v : Fin n → (epsR R ⟶ G)}
    (hw : IsLieBasis w) (hv : ∀ i, IsTangent (v i))
    (e : ∀ i, spMap (dualMapR f) ≫ (v i).left = spMap (dualMapR f) ≫ (w i).left) : IsLieBasis v := by
  obtain ⟨x, hx, hxw⟩ := chart_of_basis hw
  have key : ∀ (u : Fin n → (epsR R ⟶ G)) (hu : ∀ i, Chart.IsTan (u i)) (t : epsR R ⟶ G) (ht : Chart.IsTan t) (c : Fin n → R),
      IsLieComb c u t ↔ tcoord hx t ht = ∑ i, c i • tcoord hx (u i) (hu i) := fun u hu t ht c => by
    obtain ⟨h, e⟩ := prodPts_tan hx c u hu
    rw [isLieComb_iff]
    exact ⟨fun hc => by subst hc; exact e, fun hc => tan_ext hx ht h (hc.trans e.symm)⟩
  have tw : ∀ i, Chart.IsTan (w i) := fun i => (isTan_iff _).2 (hw.1 i)
  have tv : ∀ i, Chart.IsTan (v i) := fun i => (isTan_iff _).2 (hv i)
  have cw : ∀ i, tcoord hx (w i) (tw i) = Pi.single i 1 := fun i => tcoord_eq hx _ _ _ (hxw i)
  have kw : ∀ (t : epsR R ⟶ G) (ht : Chart.IsTan t), IsLieComb (tcoord hx t ht) w t := fun t ht =>
    (key w tw t ht _).2 (by simp only [cw]; exact (sum_single _).symm)
  let N : Matrix (Fin n) (Fin n) R := Matrix.of fun i => tcoord hx (v i) (tv i)
  choose bar hbar using exists_bar (G := G) f
  have gp := isGrpPullback_pullback G (spMap f)
  have hb := isLieBasis_baseChange f gp hw (v' := fun i => bar (w i)) (fun i => hbar _)
  have hN : N.map f = 1 := by
    ext i k
    have a := (lieComb_baseChange R A f G _ _ gp n w (v i) _ (fun i => bar (w i)) (bar (w i)) (fun i => hbar _)
      (kw _ (tv i))).1 ((hbar _).trans (e i).symm)
    have a' := (lieComb_baseChange R A f G _ _ gp n w (w i) _ (fun i => bar (w i)) (bar (w i)) (fun i => hbar _)
      (kw _ (tw i))).1 (hbar _)
    have := congrFun ((hb.2 _ (hb.1 i)).unique a a') k
    rw [cw] at this
    refine this.trans ?_
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  have hdet : IsUnit N.det := by
    refine IsUnit.of_map f _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hN, Matrix.det_one]
    exact isUnit_one
  have hsum : ∀ c : Fin n → R, ∑ i, c i • tcoord hx (v i) (tv i) = Matrix.vecMul c N := fun c =>
    (Matrix.vecMul_eq_sum c N).symm
  refine ⟨hv, fun t ht => ?_⟩
  have ht' := (isTan_iff _).2 ht
  simp only [key v tv t ht', hsum]
  refine ⟨Matrix.vecMul (tcoord hx t ht') N⁻¹, ?_, fun c hc => ?_⟩
  · simp only [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]
  · rw [hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
end GlobalTheory.ConstLie
