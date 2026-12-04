-- Prove2me | Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalBasisCoeffDiscExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:49:38.787599+00:00
-- url     : https://prove2.me/theorems/28c47865-9171-5251-b381-008e9ea515cd
-- title:
--   Exists Topological Basis Coeff Disc Extension
-- statement:
--   Definitions and structural lemmas for Exists Topological Basis Coeff Disc Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTopologicalBasisCoeffDiscExtension.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscCoeff
theorem isLocalization_int (l : ℕ) {B : Type} [CommRing B] (u : B) (ρ : ℝ≥0) :
    IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers (l : ℤ))) (PreDisc l u ρ) := by
  have h : Algebra.algebraMapSubmonoid B (Submonoid.powers (l : ℤ)) = Submonoid.powers (l : B) := by
    simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  rw [h]; infer_instance
instance (l : ℕ) {B : Type} [CommRing B] (u : B) (ρ : ℝ≥0) :
    IsLocalizedModule (Submonoid.powers (l : ℤ)) (IsScalarTower.toAlgHom ℤ B (PreDisc l u ρ)).toLinearMap :=
  isLocalizedModule_iff_isLocalization.mpr (isLocalization_int l u ρ)
variable {l : ℕ}
theorem natCast_mul_invSelf {B : Type} [CommRing B] {u : B} {ρ : ℝ≥0} :
    (l : PreDisc l u ρ) * IsLocalization.Away.invSelf (l : B) = 1 := by
  rw [← map_natCast (algebraMap B (PreDisc l u ρ)), IsLocalization.Away.mul_invSelf]
theorem pow_mul_mono {B : Type} [CommRing B] {u : B} {ρ : ℝ≥0} (a : B) (n : ℕ) :
    (l : PreDisc l u ρ) ^ n * (algebraMap B (PreDisc l u ρ) a * IsLocalization.Away.invSelf (l : B) ^ n) =
      algebraMap B (PreDisc l u ρ) a := by
  rw [mul_left_comm, ← mul_pow, natCast_mul_invSelf, one_pow, mul_one]
variable (l) {A S : Type} [CommRing A] [CommRing S] (s : S →+* A) (u : S) (ρ : ℝ≥0) (c : A →+ S)
def preCoeff : PreDisc l (s u) ρ →ₗ[ℤ] PreDisc l u ρ :=
  IsLocalizedModule.lift (Submonoid.powers (l : ℤ)) (IsScalarTower.toAlgHom ℤ A (PreDisc l (s u) ρ)).toLinearMap
    ((IsScalarTower.toAlgHom ℤ S (PreDisc l u ρ)).toLinearMap.comp c.toIntLinearMap)
    (IsLocalizedModule.map_units (IsScalarTower.toAlgHom ℤ S (PreDisc l u ρ)).toLinearMap)
variable {l s u ρ c}
theorem preCoeff_alg (a : A) :
    preCoeff l s u ρ c (algebraMap A _ a) = algebraMap S (PreDisc l u ρ) (c a) :=
  IsLocalizedModule.lift_apply _ _ _ _ a
theorem preCoeff_mono (a : A) (n : ℕ) :
    preCoeff l s u ρ c (algebraMap A _ a * IsLocalization.Away.invSelf (l : A) ^ n) =
      algebraMap S (PreDisc l u ρ) (c a) * IsLocalization.Away.invSelf (l : S) ^ n := by
  have hl : IsUnit (l : PreDisc l u ρ) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := PreDisc l u ρ) (l : S)
    rwa [map_natCast] at this
  refine (hl.pow n).mul_left_cancel ?_
  rw [pow_mul_mono]
  have e : ((l : ℤ) ^ n) • (algebraMap A (PreDisc l (s u) ρ) a * IsLocalization.Away.invSelf (l : A) ^ n) =
      algebraMap A _ a := by
    rw [zsmul_eq_mul]; push_cast; exact pow_mul_mono a n
  have e2 := congrArg (preCoeff l s u ρ c) e
  rw [LinearMap.map_smul, zsmul_eq_mul, preCoeff_alg] at e2
  push_cast at e2
  exact e2
variable (hc : ∀ a x, c (s a * x) = a * c x)
include hc
theorem norm_preCoeff_le (y : PreDisc l (s u) ρ) : ‖preCoeff l s u ρ c y‖ ≤ ‖y‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := (norm_nonneg y).trans_lt hr
  have hy := mem_ball_of_gauge_lt l (s u) ρ hr
  suffices h : ∀ x ∈ ball l (s u) ρ r, ∀ a : A, preCoeff l s u ρ c (a • x) ∈ ball l u ρ r by
    have h1 := h y hy 1
    rw [one_smul] at h1
    exact gauge_le l u ρ hr0 h1
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, k, h1, rfl⟩ := hx
    intro a'
    have e : a' • (algebraMap A (PreDisc l (s u) ρ) ((l : A) ^ a * s u ^ b) * IsLocalization.Away.invSelf (l : A) ^ k) =
        algebraMap A _ (s ((l : S) ^ a * u ^ b) * a') * IsLocalization.Away.invSelf (l : A) ^ k := by
      simp only [Algebra.smul_def, map_mul, map_pow, map_natCast]; ring
    have e2 : algebraMap S (PreDisc l u ρ) (c (s ((l : S) ^ a * u ^ b) * a')) * IsLocalization.Away.invSelf (l : S) ^ k =
        c a' • (algebraMap S (PreDisc l u ρ) ((l : S) ^ a * u ^ b) * IsLocalization.Away.invSelf (l : S) ^ k) := by
      rw [hc, Algebra.smul_def, map_mul]; ring
    rw [e, preCoeff_mono, e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, k, h1, rfl⟩)
  | zero => intro a'; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro a'; rw [smul_add, map_add]; exact add_mem (hx a') (hy a')
  | smul a x _ hx => intro a'; rw [smul_smul]; exact hx _
theorem continuous_preCoeff : Continuous (preCoeff l s u ρ c).toAddMonoidHom :=
  AddMonoidHomClass.continuous_of_bound (preCoeff l s u ρ c).toAddMonoidHom 1
    fun y => (norm_preCoeff_le hc y).trans (one_mul _).ge
variable (l s u ρ c)
def discCoeff : Disc l (s u) ρ →+ Disc l u ρ :=
  (preCoeff l s u ρ c).toAddMonoidHom.completion (continuous_preCoeff hc)
variable {l s u ρ c}
end GlobalTheory.BSP.DiscCoeff


