-- Prove2me | Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:41:40.55484+00:00
-- url     : https://prove2.me/theorems/d6f42e3c-ecbb-5e0d-a602-a55d37020c55
-- title:
--   Exists Wach Prism Over Integers
-- statement:
--   Definitions and structural lemmas for Exists Wach Prism Over Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachPrismOverIntegers.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOneStatement
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinfStatement
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_Cyc_XX_QQ_properties
import Theorems.hex_db.hex_98.Thm_GlobalTheory_Cyc_act_laws
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_EmbThroughCompletion_mem_OL_iff
import Theorems.hex_03.hex_82.Thm_GlobalTheory_EmbThroughCompletion_not_isUnit_iff
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_MemLoc_FilPrincipal_isAdicComplete_span
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_fb.hex_3a.Thm_GlobalTheory_PrismS_constantCoeff_act
import Theorems.hex_5c.hex_52.Thm_GlobalTheory_PrismS_isAdicComplete_span
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_PrismS_map_QQ
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_PrismS_map_act
import Theorems.hex_37.hex_03.Thm_GlobalTheory_PrismS_phiS_apply
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_PrismS_phiS_lift
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_RingIface_sigO_coe
import Theorems.hex_4c.hex_a2.Thm_GlobalTheory_UnramValue_norm_of_mem_unramified_subfield
import Theorems.hex_ad.hex_9c.Thm_IntegralActionCoe_Bridge_sigO_coe
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_d4.hex_7a.Thm_P2M_GlobalTheory_Prism_Delta_map___of_map___51a3f1233256
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.Cyc PowerSeries
open scoped Formalism.Per
namespace GlobalTheory.PrismS
variable {l : ℕ} [hl : Fact l.Prime]
theorem dvd_of_not_isUnit (K : FinExt l) (w : WK K) (hw : ¬ IsUnit w) : (l : WK K) ∣ w := by
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  rw [GlobalTheory.EmbThroughCompletion.not_isUnit_iff] at hw
  have hl0 : (l : ↥(K0 K)) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero
  have hn : ‖(l : Om l)‖ = (l : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), PadicAlgCl.norm_extends, Padic.norm_p]
  have hm : (w : ↥(K0 K)) / (l : ↥(K0 K)) ∈ OL (unr K) := by
    rw [GlobalTheory.EmbThroughCompletion.mem_OL_iff]
    change ‖((w : ↥(K0 K)) : Om l) / (l : Om l)‖ ≤ 1
    by_cases h0 : ((w : ↥(K0 K)) : Om l) = 0
    · simp [h0]
    obtain ⟨n, h⟩ := GlobalTheory.UnramValue.norm_of_mem_unramified_subfield l K _ (w : ↥(K0 K)).2 h0
    change ‖((w : ↥(K0 K)) : Om l)‖ < 1 at hw
    rw [h, zpow_lt_one_iff_right₀ hl1] at hw
    rw [norm_div, h, hn, div_inv_eq_mul, ← zpow_add_one₀ (by positivity), zpow_le_one_iff_right₀ hl1]
    omega
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  change (w : ↥(K0 K)) = (l : ↥(K0 K)) * ((w : ↥(K0 K)) / (l : ↥(K0 K)))
  field_simp
def sigW (P : LocPrime l) (K : FinExt l) : WK K →ₐ[ℤ_[l]] WK K := embW (LL := unr K) (P.PD K).σ
theorem sigW_lift (P : LocPrime l) (K : FinExt l) (w : WK K) : ∃ b, sigW P K w = w ^ l + (l : WK K) * b := by
  obtain ⟨b, hb⟩ := dvd_of_not_isUnit K (sigW P K w - w ^ l)
    ((GlobalTheory.EmbThroughCompletion.not_isUnit_iff _ _).2 (P.PD_σ K w (norm_le_one_of_mem_OL (unr K) w)))
  exact ⟨b, by rw [← hb]; ring⟩
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
variable {AI : LocAinf l P} {R : WSer Γ} (I : IoS AI R) {io : (WK K)⟦X⟧ →+* Ainf l}
theorem series_tf (x : (WK K)⟦X⟧) (h : (l : (WK K)⟦X⟧) * x = 0) : x = 0 := by
  obtain ⟨_, _, l0, -⟩ := GlobalTheory.Per.integers_completeDVR l (unr K)
  refine (mul_eq_zero.1 h).resolve_left fun h0 => l0 ?_
  rw [← map_natCast (constantCoeff (R := WK K)), h0, map_zero]
theorem coeff_tf (x : WK K) (h : (l : WK K) * x = 0) : x = 0 := by
  obtain ⟨_, _, l0, -⟩ := GlobalTheory.Per.integers_completeDVR l (unr K)
  exact (mul_eq_zero.1 h).resolve_left l0
theorem coeff_complete (K : FinExt l) : IsAdicComplete (Ideal.span {(l : WK K)}) (WK K) := by
  obtain ⟨_, hc, -, lu, -⟩ := GlobalTheory.Per.integers_completeDVR l (unr K)
  have h : IsLocalRing.maximalIdeal (WK K) = Ideal.span {(l : WK K)} :=
    le_antisymm (fun w hw => Ideal.mem_span_singleton.2 (dvd_of_not_isUnit K w hw))
      ((Ideal.span_singleton_le_iff_mem _).2 lu)
  rwa [h] at hc
theorem coeff_not_isUnit (K : FinExt l) : ¬ IsUnit (l : WK K) := by
  obtain ⟨_, -, -, lu, -⟩ := GlobalTheory.Per.integers_completeDVR l (unr K)
  exact lu
def prismS (P : LocPrime l) (hs : 1 ≤ s) (f : (WK K)⟦X⟧ →+* OC l) (hf : RingHom.ker f = Ideal.span {QQ l (WK K) s})
    (str : ↥(OL K) →+* (WK K)⟦X⟧ ⧸ Ideal.span {QQ l (WK K) s}) : Obj l ↥(OL K) where
  A := (WK K)⟦X⟧
  D := Delta.ofLift l (phiS (sigW P K)) series_tf (phiS_lift _ (coeff_not_isUnit K) (sigW_lift P K))
  I := Ideal.span {QQ l (WK K) s}
  inv := invertible_span_singleton (mem_nonZeroDivisors_of_ne_zero fun h => coeff_not_isUnit K (by
    have h1 := (XX_QQ_properties l (WK K) s hs).2.2.1
    rw [h, map_zero] at h1
    exact absurd (coeff_tf (K := K) 1 (by rw [← h1, zero_mul])) one_ne_zero))
  complete := by
    obtain ⟨-, -, -, ⟨b, hb⟩, -⟩ := XX_QQ_properties l (WK K) s hs
    have := coeff_complete K
    have h := isAdicComplete_span (l : WK K) (QQ l (WK K) s) b _
      (Nat.mul_pos (pow_pos hl.out.pos (s - 1)) (Nat.sub_pos_of_lt hl.out.one_lt))
      (by rw [map_natCast]; exact hb)
    rwa [map_natCast] at h
  l_mem := by
    obtain ⟨h1, -, -, -, ⟨b, hb⟩, -⟩ := XX_QQ_properties l (WK K) s hs
    have h2 : PowerSeries.map (sigW P K).toRingHom (XX l (WK K) s) = XX l (WK K) s := by simp [XX]
    have h3 : phiS (sigW P K) (QQ l (WK K) s) = l + XX l (WK K) s * QQ l (WK K) s * phiS (sigW P K) b := by
      conv_lhs => rw [hb, map_add, map_natCast, map_mul, phiS_apply _ (XX l (WK K) s), h1, map_mul, h2, map_QQ]
    have h4 : (l : (WK K)⟦X⟧) = QQ l (WK K) s * (-(XX l (WK K) s * phiS (sigW P K) b)) +
        phiS (sigW P K) (QQ l (WK K) s) := by rw [h3]; ring
    rw [h4]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      (Ideal.mem_map_of_mem (phiS (sigW P K)) (Ideal.mem_span_singleton_self _))
  bdd := ⟨0, fun x ⟨m, hm⟩ => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← hf,
      RingHom.mem_ker, map_mul, map_pow, map_natCast] at hm
    rw [pow_zero, one_mul, Ideal.Quotient.eq_zero_iff_mem, ← hf, RingHom.mem_ker]
    exact (mul_eq_zero.1 hm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero))⟩
  str := str
def prismW (P : LocPrime l) (str : ↥(OL K) →+* WK K ⧸ Ideal.span {(l : WK K)}) : Obj l ↥(OL K) where
  A := WK K
  D := Delta.ofLift l (sigW P K).toRingHom coeff_tf (sigW_lift P K)
  I := Ideal.span {(l : WK K)}
  inv := invertible_span_singleton (mem_nonZeroDivisors_of_ne_zero fun h =>
    one_ne_zero (coeff_tf (K := K) 1 (by rw [h, zero_mul])))
  complete := by rw [sup_idem]; exact coeff_complete K
  l_mem := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  bdd := ⟨1, fun x _ => by
    have : ((l : ℕ) : WK K ⧸ Ideal.span {(l : WK K)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [pow_one, this, zero_mul]⟩
  str := str
theorem span_QQ_le (hs : 1 ≤ s) : Ideal.span {QQ l (WK K) s} ≤
    (Ideal.span {(l : WK K)}).comap (constantCoeff (R := WK K)) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, (XX_QQ_properties l (WK K) s hs).2.2.1]
  exact Ideal.mem_span_singleton_self _
variable {f : (WK K)⟦X⟧ →+* OC l} {str : ↥(OL K) →+* (WK K)⟦X⟧ ⧸ Ideal.span {QQ l (WK K) s}}
def evHom (P : LocPrime l) (hs : 1 ≤ s) (hf : RingHom.ker f = Ideal.span {QQ l (WK K) s})
    (str : ↥(OL K) →+* (WK K)⟦X⟧ ⧸ Ideal.span {QQ l (WK K) s}) :
    Hom (prismS P hs f hf str) (prismW P
      ((Ideal.quotientMap (Ideal.span {(l : WK K)}) constantCoeff (span_QQ_le (K := K) hs)).comp str)) where
  f := constantCoeff (R := WK K)
  f_δ := Delta.map_δ_of_map_φ _ _ (coeff_tf (K := K)) _ fun (a : (WK K)⟦X⟧) => by
    change constantCoeff (PowerSeries.map (sigW P K).toRingHom (act l (WK K) _ a)) =
      (sigW P K).toRingHom (constantCoeff a)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_act]
  f_I _ ha := span_QQ_le (K := K) hs ha
  f_str _ _ h :=
    congrArg (Ideal.quotientMap (Ideal.span {(l : WK K)}) constantCoeff (span_QQ_le (K := K) hs)) h
def ioHom (P : LocPrime l) (hs : 1 ≤ s) (io : (WK K)⟦X⟧ →+* Ainf l)
    (hf : RingHom.ker ((Formalism.Per.θ l).comp io) = Ideal.span {QQ l (WK K) s})
    (hstr : ∀ x a, Ideal.Quotient.mk _ a = str x ↔ (Formalism.Per.θ l).comp io a = intToOC K x)
    (hφ : ∀ x, io (phiS (sigW P K) x) = WittVector.frobenius (io x)) :
    Hom (prismS P hs _ hf str) (ainfObj K) where
  f := io
  f_δ := Delta.map_δ_of_map_φ _ _ ainf_torsionFree _ hφ
  f_I _ ha := hf.ge ha
  f_str x a h := ((isAinf_ainfObj K).mk_eq_str_iff x (io a)).2 ((hstr x a).1 h)
theorem act_phiS (c : ℤ_[l]) (x : (WK K)⟦X⟧) :
    act l (WK K) c (phiS (sigW P K) x) = phiS (sigW P K) (act l (WK K) c x) := by
  have h := (act_laws l (WK K)).2.1
  rw [phiS_apply, phiS_apply, ← map_act, phi, h, h, mul_comm]
def actHom (P : LocPrime l) (hs : 1 ≤ s) (hf : RingHom.ker f = Ideal.span {QQ l (WK K) s})
    (hstr : ∀ x a, Ideal.Quotient.mk _ a = str x ↔ f a = intToOC K x) (g : ↥(GK K)) (c : ℤ_[l])
    (hg : ∀ x, f (act l (WK K) c x) = Formalism.Per.σO (g : GQ l) (f x)) :
    Hom (prismS P hs f hf str) (prismS P hs f hf str) where
  f := (act l (WK K) c).toRingHom
  f_δ := Delta.map_δ_of_map_φ (A := (WK K)⟦X⟧) (B := (WK K)⟦X⟧) _ _ (series_tf (K := K))
    (act l (WK K) c).toRingHom (act_phiS (P := P) (K := K) c)
  f_I a ha := hf.le ((hg a).trans (by rw [show f a = 0 from hf.ge ha, map_zero]))
  f_str x a h := (hstr x _).2 ((hg a).trans (by
    rw [(hstr x a).1 h]
    apply Subtype.ext
    refine (GlobalTheory.RingIface.sigO_coe _ _ _).trans ?_
    change Formalism.Per.σC (g : GQ l) (((x : ↥K.1) : Om l) : ℂ_[l]) = (((x : ↥K.1) : Om l) : ℂ_[l])
    rw [GlobalTheory.RingBasics.σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (x : ↥K.1).2]))
end GlobalTheory.PrismS


