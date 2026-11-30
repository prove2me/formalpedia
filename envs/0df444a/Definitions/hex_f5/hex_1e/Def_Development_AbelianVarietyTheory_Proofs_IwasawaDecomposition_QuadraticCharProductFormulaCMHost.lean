-- Prove2me | Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:15:35.056053+00:00
-- url     : https://prove2.me/theorems/f51eb152-7ab5-4779-a6d6-1045a3dbbe8a
-- title:
--   Quadratic Char Product Formula CMHost
-- statement:
--   Definitions and structural lemmas for Quadratic Char Product Formula CMHost, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticCharProductFormulaCMHost.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace GlobalTheory.EtaProduct
section General
variable {F : Type} [Field F] [NumberField F]
theorem val_ne_zero (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) : v.valuation F (a : F) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr a.ne_zero
theorem ordF_mul (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    ordF v (a * b) = ordF v a + ordF v b := by
  unfold ordF
  rw [Units.val_mul, map_mul, WithZero.log_mul (val_ne_zero v a) (val_ne_zero v b)]
  ring
theorem val_eq_exp (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    v.valuation F (a : F) = WithZero.exp (-ordF v a) := by
  unfold ordF
  rw [neg_neg, WithZero.exp_log (val_ne_zero v a)]
theorem finite_ordF (a : Fˣ) : {v : HeightOneSpectrum (𝓞 F) | ordF v a ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) (a : F)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) ((a⁻¹ : Fˣ) : F))).subset fun v hv => ?_
  have h1 := val_eq_exp v a
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, Units.val_inv_eq_inv_val,
    map_inv₀, h1, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hv ⊢
  omega
variable (L : Type) [Field L] [NumberField L] [Algebra F L]
theorem etaFin_mul (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    etaFin (L := L) F v (a * b) = etaFin (L := L) F v a * etaFin (L := L) F v b := by
  unfold etaFin
  split_ifs
  · rw [ordF_mul, zpow_add]
  · simp
theorem etaFin_finite (a : Fˣ) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) => etaFin (L := L) F v a := by
  refine (finite_ordF a).subset fun v hv h0 => hv ?_
  simp [etaFin, h0]
omit [NumberField F] in
theorem etaInf_mul_abs [IsTotallyReal F] (w : InfinitePlace F) (a : Fˣ) :
    (etaInf F w a : ℂ) * (w (a : F) : ℝ) = w.embedding (a : F) := by
  have hr := IsTotallyReal.complexEmbedding_isReal w.embedding
  have h1 : w.embedding (a : F) = (hr.embedding (a : F) : ℝ) :=
    (ComplexEmbedding.IsReal.coe_embedding_apply hr _).symm
  rw [← InfinitePlace.norm_embedding_eq, etaInf, h1, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_of_neg h]; simp
  · rw [abs_of_nonneg (not_lt.mp h)]; simp
omit [NumberField F] in
theorem etaInf_mul [IsTotallyReal F] (w : InfinitePlace F) (a b : Fˣ) :
    etaInf F w (a * b) = etaInf F w a * etaInf F w b := by
  have h := etaInf_mul_abs w (a * b)
  rw [Units.val_mul, map_mul, map_mul, ← etaInf_mul_abs w a, ← etaInf_mul_abs w b] at h
  have ha : ((w (a : F) : ℝ) : ℂ) ≠ 0 := by simp
  have hb : ((w (b : F) : ℝ) : ℂ) ≠ 0 := by simp
  apply Units.ext
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  push_cast at h ⊢
  linear_combination h
noncomputable def etaAll [IsTotallyReal F] : Fˣ →* ℂˣ :=
  MonoidHom.mk' (fun a => (∏ᶠ v : HeightOneSpectrum (𝓞 F), etaFin (L := L) F v a) *
    ∏ w : InfinitePlace F, etaInf F w a) fun a b => by
    simp only [etaFin_mul, etaInf_mul]
    rw [finprod_mul_distrib (etaFin_finite L a) (etaFin_finite L b), Finset.prod_mul_distrib,
      mul_mul_mul_comm]
end General
section CM
open GlobalTheory.Mem.Chr
variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation3 "K⁺" => maximalRealSubfield K
variable (hu : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield K)),
  (Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 2 ∨
    ((Ideal.primesOver v.asIdeal (𝓞 K)).ncard = 1 ∧ v.asIdeal.inertiaDegIn (𝓞 K) = 2))
include hu
end CM
end GlobalTheory.EtaProduct


