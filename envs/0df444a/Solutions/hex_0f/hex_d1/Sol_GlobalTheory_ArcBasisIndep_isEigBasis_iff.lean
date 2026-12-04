-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.isEigBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:17.179485+00:00
-- url     : https://prove2.me/submissions/6789f530-6350-4f11-b335-59df537d3928

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_fd.hex_50.Thm_GlobalTheory_ArcBasisIndep_eig_const_iff
import Theorems.hex_22.hex_00.Thm_GlobalTheory_ArcBasisIndep_comb_const_iff
import Theorems.hex_33.hex_76.Thm_GlobalTheory_ArcBasisIndep_eigBasis_powerSeries_iff
import Theorems.hex_a6.hex_a9.Thm_GlobalTheory_ArcBasisIndep_isTangent_prodPts
import Theorems.hex_99.hex_51.Thm_GlobalTheory_ArcBasisIndep_comb_prodPts_iff
import Theorems.hex_8d.hex_e0.Thm_GlobalTheory_ArcBasisIndep_eig_prodPts_iff
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_ArcBasisIndep_gtComb_iff_isLieComb
import Theorems.hex_47.hex_57.Thm_GlobalTheory_ArcBasisIndep_isEig_iff
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_ConstLie_exists_const_basis
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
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
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.TorusModel Formalism.L2.Pj Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts isLieComb_iff)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A]
  [IsDomain A] {b : O →+* A} (hG : GlobalFnsSt) {a : ArcIn Dw l β A b}
variable [IsLocalRing A] [IsNoetherianRing A] {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
include hG
namespace GlobalTheory.ArcBasisIndep
theorem _root_.solution (r : 𝓞 E →+* A) {m : ℕ} {u : Fin m → GtPt a.D₀ (epsR A)}
    {v : Fin m → (epsR (PowerSeries A) ⟶ W.t.G)} (hu : ∀ i, LieImg W (u i) (v i)) :
    IsEigBasis hG r u ↔ (∀ k, IsTangent (v k) ∧ ∀ x : 𝓞 E,
        (v k ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (r x))) ≫ (v k).left) ∧
      ∀ w, IsTangent w → (∀ x : 𝓞 E,
        (w ≫ W.t.act.act x).left = spMap (epsScaleR (PowerSeries.C (R := A) (r x))) ≫ w.left) →
        ∃! cf : Fin m → PowerSeries A, IsLieComb cf v w := by
  have ex := GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y A b a χ W
  refine (and_congr_left' (forall_congr' fun k =>
    and_congr ((ex _).2 _ (hu k)) (isEig_iff hG W r (hu k)))).trans (and_congr_right fun h => ?_)
  have := W.P.U.smooth
  obtain ⟨g, s, t, M, hs, ht, hc, hM⟩ := exists_const_basis hG E H Dw l Xo c O β Y A b a χ W
  have img : ∀ z ν, GtComb z s ν → LieImg W ν (prodPts (fun j => PowerSeries.C (R := A) (z j)) t) := fun z ν H =>
    (GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hG E _ Dw l Xo c O β Y A b a χ W g z s ν t _ (fun i => (hs i).2) H).2 ((isLieComb_iff _ _ _).2 rfl)
  have eig : ∀ (z : Fin g → PowerSeries A) x, ((prodPts z t : epsR _ ⟶ W.t.G) ≫ W.t.act.act x).left =
      spMap (epsScaleR (PowerSeries.C (R := A) (r x))) ≫ (prodPts z t : epsR _ ⟶ W.t.G).left ↔
      z ᵥ* (M x).map (PowerSeries.C (R := A)) = PowerSeries.C (R := A) (r x) • z := fun z x =>
    have := W.t.act.hom x
    eig_prodPts_iff ht _ ((M x).map (PowerSeries.C (R := A))) (hM x) _ z
  choose U hU using fun k => (hc (u k) (((ex _).2 _ (hu k)).2 (h k).1)).exists
  obtain rfl : v = fun k => prodPts (fun j => PowerSeries.C (R := A) (U k j)) t :=
    funext fun k => (ex _).1.unique (hu k) (img _ _ (hU k))
  refine Iff.trans ?_ ((eigBasis_powerSeries_iff M r U).symm.trans ?_)
  · have key : ∀ z ν, GtComb z s ν → (IsEig hG r ν ↔ ∀ x, z ᵥ* M x = r x • z) ∧
        ∀ cf, GtComb cf u ν ↔ z = ∑ k, cf k • U k := fun z ν H =>
      ⟨(isEig_iff hG W r (img z ν H)).trans (forall_congr' fun x => (eig _ x).trans (eig_const_iff _ _ _)),
        fun cf => (gtComb_iff_isLieComb hG W cf hu (img z ν H)).trans
          ((comb_prodPts_iff ht _ _ _).trans (comb_const_iff U cf z))⟩
    refine ⟨fun H z hz => ?_, fun H ν hν he => ?_⟩
    · obtain ⟨ν, hν⟩ := exists_gtComb z s
      simpa only [(key z ν hν).2] using
        H ν (((ex _).2 _ (img z ν hν)).2 (isTangent_prodPts ht _)) ((key z ν hν).1.2 hz)
    · obtain ⟨z, hz, -⟩ := hc ν hν
      simpa only [(key z ν hz).2] using H z ((key z ν hz).1.1 he)
  · refine ⟨fun H w hw he => ?_, fun H z hz => ?_⟩
    · obtain ⟨z, hz, -⟩ := ht.2 w hw
      obtain rfl := (isLieComb_iff _ _ _).1 hz
      exact (existsUnique_congr fun cf => comb_prodPts_iff ht cf _ z).2 (H z fun x => (eig z x).1 (he x))
    · exact (existsUnique_congr fun cf => comb_prodPts_iff ht cf _ z).1
        (H _ (isTangent_prodPts ht z) fun x => (eig z x).2 (hz x))
end GlobalTheory.ArcBasisIndep
