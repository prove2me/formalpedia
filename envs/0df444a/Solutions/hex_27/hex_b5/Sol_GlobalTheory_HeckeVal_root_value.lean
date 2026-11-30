-- Prove2me | solution 1 for GlobalTheory.HeckeVal.root_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:34.25452+00:00
-- url     : https://prove2.me/submissions/99a666a3-42c1-4bae-960a-364e40c388a7

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
namespace GlobalTheory.HeckeVal
theorem _root_.solution {E T : Type} [Field E] [NumberField E] [IsCMField E] [Fintype T]
    (emb : T → E →+* ℂ) (n : T → ℤ) (b : Eˣ) (z : ℂ) (K : ℕ) (hK : 0 < K)
    (h : z ^ K * ∏ τ, (emb τ (b : E) / (‖emb τ (b : E)‖ : ℂ)) ^ (n τ) = 1) :
    ∃ hz : z ∈ Qbar, ∀ (L : Type) [NormedField L] (ψ : Qbar →+* L),
      (∀ τ : E →+* Qbar, ‖ψ (τ b)‖ = ‖ψ (τ (IsCMField.complexConj E b))‖) → ‖ψ ⟨z, hz⟩‖ = 1 := by
  have hmem : ∀ (t : T) (e : E), emb t e ∈ Qbar := fun t e => by
    rw [mem_algebraicClosure_iff]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (emb t).toRatAlgHom
  let τ' : T → E →+* Qbar := fun t => (emb t).codRestrict Qbar (hmem t)
  let w : Qbar := ∏ t, (τ' t b / τ' t (IsCMField.complexConj E b)) ^ (n t)
  have hw : (w : ℂ) = (∏ τ, (emb τ (b : E) / (‖emb τ (b : E)‖ : ℂ)) ^ (n τ)) ^ 2 := by
    have : (w : ℂ) = algebraMap Qbar ℂ w := rfl
    rw [this, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow₀, map_div₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    congr 1
    show emb t b / emb t (IsCMField.complexConj E b) = _
    have h0 : emb t b ≠ 0 := (map_ne_zero _).2 b.ne_zero
    rw [IsCMField.complexEmbedding_complexConj, div_pow, ← Complex.mul_conj', pow_two,
      mul_div_mul_left _ _ h0]
  have h2 : z ^ (K * 2) * w = 1 := by
    rw [hw, pow_mul, ← mul_pow, h, one_pow]
  have hK2 : 0 < K * 2 := by omega
  have hz : z ∈ Qbar := by
    rw [mem_algebraicClosure_iff]
    refine IsAlgebraic.of_pow hK2 ?_
    rw [eq_inv_of_mul_eq_one_left h2]
    exact mem_algebraicClosure_iff.1 (inv_mem w.2)
  refine ⟨hz, fun L _ ψ hψ => ?_⟩
  have h3 : (⟨z, hz⟩ : Qbar) ^ (K * 2) * w = 1 := Subtype.ext h2
  have h4 : ‖ψ w‖ = 1 := by
    simp only [w, map_prod, norm_prod, map_zpow₀, norm_zpow, map_div₀, norm_div]
    refine Finset.prod_eq_one fun t _ => ?_
    have h0 : ‖ψ (τ' t b)‖ ≠ 0 :=
      norm_ne_zero_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 b.ne_zero))
    rw [← hψ, div_self h0, one_zpow]
  have h5 := congrArg (fun t => ‖ψ t‖) h3
  simp only [map_mul, map_pow, norm_mul, norm_pow, h4, mul_one, map_one, norm_one] at h5
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hK2.ne').1 h5
end GlobalTheory.HeckeVal
