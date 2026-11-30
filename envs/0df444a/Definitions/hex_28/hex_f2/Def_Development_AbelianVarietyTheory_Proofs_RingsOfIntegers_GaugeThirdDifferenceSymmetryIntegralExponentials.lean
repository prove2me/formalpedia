-- Prove2me | Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:44.427129+00:00
-- url     : https://prove2.me/theorems/28f28e54-5cb6-5e7c-b2f2-6c52add35e07
-- title:
--   Gauge Third Difference Symmetry Integral Exponentials
-- statement:
--   Definitions and structural lemmas for Gauge Third Difference Symmetry Integral Exponentials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
namespace GlobalTheory.PlaceInt.ThetaInt
section
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
def mp {n : ℕ} (b : Pt V n d) : Pt K n d := fun i => FB.toK K (b i)
theorem expS_zero {n : ℕ} : FB.expS K (0 : PS K n d) = 1 := by
  rw [FB.expS, PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one, map_one]
theorem cc_expS {n : ℕ} (g : PS K n d) (hg : constantCoeff g = 0) : constantCoeff (FB.expS K g) = 1 := by
  have ha : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg
  have e : PowerSeries.exp K = 1 + (PowerSeries.exp K - 1) := by ring
  have h1 : PowerSeries.constantCoeff (PowerSeries.exp K - 1) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_exp, map_one, sub_self]
  rw [FB.expS, e, PowerSeries.subst_add ha, map_add, PowerSeries.constantCoeff_subst_eq_zero hg _ h1, add_zero,
    ← PowerSeries.coe_substAlgHom ha, map_one, map_one]
variable (V d) in

def intExp (hi : Function.Injective (algebraMap V K)) (n : ℕ) : AddSubgroup (PS K n d) where
  carrier := {g | constantCoeff g = 0 ∧ ∃ u : PS V n d, FB.toK K u = FB.expS K g}
  zero_mem' := ⟨map_zero _, 1, by rw [expS_zero, FB.toK, map_one]⟩
  add_mem' := by
    rintro f g ⟨hf, u, hu⟩ ⟨hg, v, hv⟩
    refine ⟨by rw [map_add, hf, hg, add_zero], u * v, ?_⟩
    rw [gt_expS_add _ _ hf hg, ← hu, ← hv, FB.toK, map_mul]
  neg_mem' := by
    rintro f ⟨hf, u, hu⟩
    have hn : constantCoeff (-f) = 0 := by rw [map_neg, hf, neg_zero]
    have h1 : constantCoeff u = 1 := by
      apply hi
      have := cc_expS K f hf
      rw [← hu] at this
      simpa [FB.toK] using this
    have hU : IsUnit u := by rw [MvPowerSeries.isUnit_iff_constantCoeff, h1]; exact isUnit_one
    obtain ⟨v, hv⟩ := hU.exists_right_inv
    refine ⟨hn, v, ?_⟩
    have e1 : FB.expS K f * FB.expS K (-f) = 1 := by
      rw [← gt_expS_add _ _ hf hn, add_neg_cancel, expS_zero]
    have e2 : FB.toK K v * FB.expS K f = 1 := by
      rw [← hu, FB.toK, FB.toK, ← map_mul, mul_comm, hv, map_one]
    calc FB.toK K v = FB.toK K v * (FB.expS K f * FB.expS K (-f)) := by rw [e1, mul_one]
      _ = _ := by rw [← mul_assoc, e2, one_mul]
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
def cls (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d) {n : ℕ} (a b : Pt V n d) :
    PS K n d ⧸ intExp V d K hi n :=
  QuotientAddGroup.mk' (intExp V d K hi n) (ev ![mp K a, mp K b] h)
end
end GlobalTheory.PlaceInt.ThetaInt
namespace GlobalTheory.PlaceInt
end GlobalTheory.PlaceInt


