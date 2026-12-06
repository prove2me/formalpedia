-- Prove2me | solution 2 for GlobalTheory.MomT.ChiUnit.chi_det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:52.626884+00:00
-- url     : https://prove2.me/submissions/66ef542d-bcec-44f8-98db-457ef2310725

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Theorems.hex_81.hex_34.Thm_GlobalTheory_MomT_ChiUnit_norm_eq_one_of_val
import Theorems.hex_d1.hex_52.Thm_GlobalTheory_MomT_ChiUnit_chi_pow
import Theorems.hex_57.hex_eb.Thm_GlobalTheory_MomT_ChiUnit_map_mem_Qbar
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP
import Theorems.hex_83.hex_d5.Thm_GlobalTheory_CharValCompare_val_star_eq_one
import Theorems.hex_db.hex_15.Thm_GlobalTheory_CharVal_DetFrame_maxV_detLat
import Theorems.hex_d3.hex_a0.Thm_GlobalTheory_CharVal_MaxV_pow
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_CharVal_MaxV_unique
import Theorems.hex_a0.hex_b1.Thm_GlobalTheory_CharVal_maxV_span_singleton
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_DetSelfDual_detLat_mul_conj
import Theorems.hex_cd.hex_6a.Thm_GlobalTheory_IdealTransport_transport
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
attribute [local simp] Formalism.L2.Host.algC_coe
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiUnit
open GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {D : D7} {X : Fields} {s : Seam D X} {χ : TaylorLogMetric.IdE D → ℂ}
namespace GlobalTheory.MomT.ChiUnit
theorem _root_.solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (χ : TaylorLogMetric.IdE D → ℂ) (p : ℕ) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (ϖ : 𝓞 X.E) (n : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E n)), X.Ok → s.Ok → TaylorLogMetric.IsChi D χ → ϖ * X.conjO ϖ = (p : 𝓞 X.E) → IsSdLat N → (∀ P : HeightOneSpectrum (𝓞 X.E), ϖ ∈ P.asIdeal → localization₂ P.asIdeal N = stdAt X.E n P) → χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) (s.lat N)) ∈ TaylorLogMetric.Qbar ∧ ‖TaylorLogMetric.lamC lam (χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D n) (s.lat N)))‖ = 1 := by
  intro D X s χ p _ lam ϖ n N _ hs hχ hϖ hN hS
  obtain ⟨-, -, -, -, -, t6⟩ := GlobalTheory.IdealTransport.transport D X s
  rw [t6]
  obtain ⟨J, h1, h2⟩ := GlobalTheory.DetSelfDual.detLat_mul_conj X.E n N hN
  obtain ⟨h, y, hh, hy, hyI, e⟩ := chi_pow hs hχ h1 h2
  have hv1 : ∀ P : HeightOneSpectrum (𝓞 X.E), ϖ ∈ P.asIdeal → P.valuation X.E y = 1 := by
    intro P hP
    have h3 : MaxV P (detLat N) 1 := by
      have := GlobalTheory.CharVal.DetFrame.maxV_detLat X.E n N P 1 (fun x => by rw [hS P hP]; rfl)
      simpa using this
    have := h3.pow h
    rw [← hyI, one_pow] at this
    exact (maxV_span_singleton y).unique this
  have hv : ∀ P : HeightOneSpectrum (𝓞 X.E), (p : 𝓞 X.E) ∈ P.asIdeal → P.valuation X.E y = 1 := by
    intro P hP
    rw [← hϖ] at hP
    rcases P.isPrime.mem_or_mem hP with hP | hP
    · exact hv1 P hP
    · have := GlobalTheory.CharValCompare.val_star_eq_one (hv1 (conjPrime₂ P) ((mem_conjP P ϖ).2 hP))
      rw [GlobalTheory.CharValCompare.conjP_conjP] at this
      have h4 := congrArg (P.valuation X.E) hy
      rwa [map_mul, this, one_mul, map_one] at h4
  let φ : X.Tau → X.E →+* TaylorLogMetric.Qbar := fun τ =>
    (s.σ₀.comp (X.emb τ)).codRestrict TaylorLogMetric.Qbar (map_mem_Qbar (s.σ₀.comp (X.emb τ)))
  have e' : χ (idTo s (detLat N)) ^ h = ((∏ τ, (φ τ y)⁻¹ : TaylorLogMetric.Qbar) : ℂ) := by
    rw [e]
    simp [φ]
  have hmem : χ (idTo s (detLat N)) ∈ TaylorLogMetric.Qbar := by
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow hh ?_)
    rw [e']
    exact mem_algebraicClosure_iff.1 (Subtype.prop _)
  refine ⟨hmem, ?_⟩
  rw [TaylorLogMetric.lamC, dif_pos hmem]
  have e2 : (⟨_, hmem⟩ : TaylorLogMetric.Qbar) ^ h = ∏ τ, (φ τ y)⁻¹ := Subtype.ext (by rw [← e']; simp)
  have e3 := congrArg (fun z => ‖lam z‖) e2
  simp only [map_pow, norm_pow, map_prod, norm_prod, map_inv₀, norm_inv] at e3
  rw [Finset.prod_eq_one (fun τ _ => by
    have := norm_eq_one_of_val (lam.comp (φ τ)) hv
    rw [RingHom.comp_apply] at this
    rw [this, inv_one])] at e3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh.ne').1 e3
end GlobalTheory.MomT.ChiUnit
