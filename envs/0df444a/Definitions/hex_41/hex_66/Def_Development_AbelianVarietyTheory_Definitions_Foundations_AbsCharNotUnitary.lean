-- Prove2me | Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:43:03.814488+00:00
-- url     : https://prove2.me/theorems/4166e132-97eb-5c42-a7ba-2134d5ea09ff
-- title:
--   Abs Char Not Unitary
-- statement:
--   Definitions and structural lemmas for Abs Char Not Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AbsCharNotUnitary.lean

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_31.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_DiagUnitsEqLocalIdele
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_70.hex_23.Thm_GlobalTheory_Idele_idealOf_unitEmbedding
import Theorems.hex_10.hex_bd.Thm_GlobalTheory_Idele_smul_eq_self_iff
import Theorems.hex_e3.hex_a3.Thm_GlobalTheory_Idele_smul_one_eq
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open NumberField IsDedekindDomain nonZeroDivisors
namespace GlobalTheory.Mem.Chr.CharModel
section Norm
variable (F : Type) [Field F] [NumberField F]
def infPart : Ideles F →* (InfiniteAdeleRing F)ˣ :=
  Units.map (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
def finPart : Ideles F →* (FiniteAdeleRing (𝓞 F) F)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
def logInf (a : (InfiniteAdeleRing F)ˣ) : ℝ :=
  ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖(a : InfiniteAdeleRing F) w‖
theorem inf_ne (a : (InfiniteAdeleRing F)ˣ) (w : InfinitePlace F) : (a : InfiniteAdeleRing F) w ≠ 0 := by
  intro h
  have h1 : (a : InfiniteAdeleRing F) w * ((a⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w = 1 :=
    congrFun a.mul_inv w
  rw [h, zero_mul] at h1
  exact zero_ne_one h1
theorem logInf_mul (a b : (InfiniteAdeleRing F)ˣ) : logInf F (a * b) = logInf F a + logInf F b := by
  unfold logInf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : ((a * b : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w =
    (a : InfiniteAdeleRing F) w * (b : InfiniteAdeleRing F) w := rfl
  rw [this, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (inf_ne F a w)) (norm_ne_zero_iff.2 (inf_ne F b w)), mul_add]
theorem continuous_logInf : Continuous (logInf F) := by
  unfold logInf
  refine continuous_finset_sum _ fun w _ => continuous_const.mul ?_
  refine Continuous.log ?_ fun a => norm_ne_zero_iff.2 (inf_ne F a w)
  have h : Continuous fun x : InfiniteAdeleRing F => x w := continuous_apply w
  exact (h.comp Units.continuous_val).norm
def logFin (t : (FiniteAdeleRing (𝓞 F) F)ˣ) : ℝ :=
  Real.log ((FractionalIdeal.absNorm (GlobalTheory.Idele.idealOf t) : ℚ) : ℝ)
theorem logFin_mul (t s : (FiniteAdeleRing (𝓞 F) F)ˣ) : logFin F (t * s) = logFin F t + logFin F s := by
  have h : ∀ t : (FiniteAdeleRing (𝓞 F) F)ˣ, ((FractionalIdeal.absNorm (GlobalTheory.Idele.idealOf t) : ℚ) : ℝ) ≠ 0 :=
    fun t => by simpa [FractionalIdeal.absNorm_eq_zero_iff] using GlobalTheory.Idele.idealOf_ne_zero t
  unfold logFin
  rw [GlobalTheory.Idele.idealOf_mul, map_mul, Rat.cast_mul, Real.log_mul (h t) (h s)]
theorem logFin_eventually : ∀ᶠ t in nhds (1 : (FiniteAdeleRing (𝓞 F) F)ˣ), logFin F t = 0 := by
  have hO : IsOpen {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  have h1 : ∀ᶠ t : (FiniteAdeleRing (𝓞 F) F)ˣ in nhds 1,
      ∀ v, (t : FiniteAdeleRing (𝓞 F) F) v ∈ v.adicCompletionIntegers F :=
    (hO.preimage (Units.continuous_val (M := FiniteAdeleRing (𝓞 F) F))).mem_nhds
      (fun v : HeightOneSpectrum (𝓞 F) => one_mem (v.adicCompletionIntegers F))
  have h2 : ∀ᶠ t in nhds (1 : (FiniteAdeleRing (𝓞 F) F)ˣ),
      ∀ v, ((t⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v ∈ v.adicCompletionIntegers F :=
    (hO.preimage Units.continuous_coe_inv).mem_nhds fun v => one_mem _
  filter_upwards [h1, h2] with t h1 h2
  have : GlobalTheory.Idele.idealOf t = 1 := by
    rw [← GlobalTheory.Idele.smul_one_eq, GlobalTheory.Idele.smul_eq_self_iff t one_ne_zero]
    intro v
    have e := congrArg Valued.v (GlobalTheory.Idele.idele_apply_mul_inv t v)
    rw [map_mul, map_one] at e
    have a1 : Valued.v ((t : FiniteAdeleRing (𝓞 F) F) v) ≤ 1 := h1 v
    have a2 : Valued.v (((t⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v) ≤ 1 := h2 v
    refine le_antisymm a1 ?_
    rw [← e]
    exact mul_le_of_le_one_right' a2
  simp [logFin, this]
def logNorm (a : Ideles F) : ℝ := logInf F (infPart F a) - logFin F (finPart F a)
theorem logNorm_mul (a b : Ideles F) : logNorm F (a * b) = logNorm F a + logNorm F b := by
  unfold logNorm
  rw [map_mul, map_mul, logInf_mul, logFin_mul]
  ring
theorem logInf_principal (x : Fˣ) :
    logInf F (infPart F (diagUnits F x)) = Real.log ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
  rw [← InfiniteAdeleRing.coe_norm_eq_abs_norm, InfiniteAdeleRing.norm_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_pow]
    rfl
  · intro w _
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (inf_ne F (infPart F (diagUnits F x)) w))
theorem logNorm_principal (x : Fˣ) : logNorm F (diagUnits F x) = 0 := by
  have h1 : finPart F (diagUnits F x) = FiniteAdeleRing.unitEmbedding (𝓞 F) F x := Units.ext rfl
  unfold logNorm logFin
  rw [h1, GlobalTheory.Idele.idealOf_unitEmbedding, FractionalIdeal.absNorm_span_singleton, sub_eq_zero, logInf_principal]
def absHom (s : ℂ) : Ideles F →* ℂˣ :=
  MonoidHom.mk' (fun a => Units.mk0 (Complex.exp (s * logNorm F a)) (Complex.exp_ne_zero _)) fun a b => by
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0]
    rw [logNorm_mul, ← Complex.exp_add]; push_cast; ring_nf
theorem absHom_val (s : ℂ) (a : Ideles F) : ((absHom F s a : ℂˣ) : ℂ) = Complex.exp (s * logNorm F a) := rfl
theorem continuous_logNorm : Continuous (logNorm F) := by
  let f : Ideles F →* Multiplicative ℝ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (logNorm F a))
    fun a b => by rw [logNorm_mul]; rfl
  have c1 : Continuous (infPart F) := Continuous.units_map _ continuous_fst
  have c2 : Continuous (finPart F) := Continuous.units_map _ continuous_snd
  have h : ∀ᶠ a in nhds (1 : Ideles F), logFin F (finPart F a) = 0 := by
    have := c2.continuousAt (x := 1)
    rw [ContinuousAt, map_one] at this
    exact this.eventually (logFin_eventually F)
  have hf : Continuous f := by
    refine continuous_of_continuousAt_one _ ?_
    refine ContinuousAt.congr (f := fun a => Multiplicative.ofAdd (logInf F (infPart F a)))
      (continuous_ofAdd.comp ((continuous_logInf F).comp c1)).continuousAt ?_
    filter_upwards [h] with a ha
    change _ = Multiplicative.ofAdd (logNorm F a)
    rw [logNorm, ha, sub_zero]
  exact continuous_toAdd.comp hf
theorem continuous_absHom (s : ℂ) : Continuous (absHom F s) := by
  have h : ∀ s : ℂ, Continuous fun a : Ideles F => Complex.exp (s * logNorm F a) := fun s =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logNorm F)))
  refine Units.continuous_iff.2 ⟨h s, ?_⟩
  refine (h (-s)).congr fun a => ?_
  rw [Units.val_inv_eq_inv_val, absHom_val, ← Complex.exp_neg, neg_mul]
def absChar (s : ℂ) : HChar F :=
  ⟨absHom F s, continuous_absHom F s, fun k => Units.ext (by rw [absHom_val, logNorm_principal]; simp)⟩
variable {F}
end Norm
section Product
variable {F : Type} [Field F] [NumberField F]
open Classical in

def cut (a : FiniteAdeleRing (𝓞 F) F) (T : Finset (HeightOneSpectrum (𝓞 F))) : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun v => if v ∈ T then a v else 1, by
    refine Filter.eventually_cofinite.mpr (T.finite_toSet.subset fun w hw => ?_)
    by_contra h
    apply hw
    have h' : w ∉ T := h
    simp only [h', if_false]
    exact one_mem _⟩
end Product
section HostData
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
end HostData
end GlobalTheory.Mem.Chr.CharModel


