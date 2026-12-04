-- Prove2me | solution 1 for GlobalTheory.GO.exists_plTie_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:36.4779+00:00
-- url     : https://prove2.me/submissions/cd0c3943-1427-4035-8525-60e8c60b7d66

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLiftStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbeddingStatement
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrimeStatement
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadraticStatement
import Definitions.hex_55.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrderStatement
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Theorems.hex_cb.hex_19.Thm_GlobalTheory_GO_mem_primeUnder
import Theorems.hex_12.hex_85.Thm_GlobalTheory_GO_intAt_primeUnder
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_99.hex_30.Thm_GlobalTheory_T_coset_decomposition_even_order
import Theorems.hex_53.hex_99.Thm_GlobalTheory_T_exists_dvr_extension_embedding
import Theorems.hex_40.hex_47.Thm_GlobalTheory_T_exists_dvr_frobenius_lift
import Theorems.hex_56.hex_b2.Thm_GlobalTheory_T_frobenius_decomposition_unramified_prime
import Theorems.hex_ea.hex_a0.Thm_GlobalTheory_T_frobenius_nontrivial_on_inert_quadratic
import Theorems.hex_5f.hex_f9.Thm_GlobalTheory_T_galois_index_two_cm_conjugation
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO
namespace GlobalTheory.GO
theorem _root_.solution (X : Fields) (hX : X.Core) (hG : IsGalois ℚ X.E) (hab : ∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s)
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hur : Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {(p : ℤ)}))
    (hin : (Ideal.span {((p : ℕ) : 𝓞 X.Kq)}).IsPrime)
    (hsp : ∀ Q : HeightOneSpectrum (𝓞 X.E), ((p : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q)
    (m r : ℕ) (lam : X.Tau → DomWeight (m + 1)) (c : ℤ) :
    ∃ (O Kf : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Field Kf) (_ : Algebra O Kf)
      (P : Places p O Kf) (hm : P.m = m), P.r = r ∧ 0 < P.nV ∧
        ∃ T : PlTie X P, T.WtEq (congrArg (· + 1) hm.symm) lam c := by
  obtain ⟨Q, φ, hpQ, hpQ2, hφ, hcard, hstab, htr⟩ := GlobalTheory.T.frobenius_decomposition_unramified_prime X.E p hp hur
  obtain ⟨τ₀, H, γ, cc, hH, hfix, hγ, hcc, hcH⟩ := GlobalTheory.T.galois_index_two_cm_conjugation X hX hG
  have hcO : ∀ x : 𝓞 X.E, cO X.E x = cc • x := fun x => RingOfIntegers.ext (hcc x).symm
  have hc2 : cc * cc = 1 := AlgEquiv.ext fun x => by simp [hcc]
  have hφH : φ ∉ H := fun h => by
    obtain ⟨x, hx, hne⟩ := GlobalTheory.T.frobenius_nontrivial_on_inert_quadratic X.E X.Kq p Q φ hp hX.quad hin hpQ hφ
    exact hne (hfix φ h x hx)
  have hcz : cc ∉ Subgroup.zpowers φ := fun h => hsp Q hpQ (HeightOneSpectrum.ext (Ideal.ext fun x => by
    rw [mem_conjP, hcO, (hstab cc).2 h]))
  obtain ⟨h2, hev, N, g, pos, hN, hpos, hinj, hne, hall⟩ := GlobalTheory.T.coset_decomposition_even_order _ H φ cc hab hH hφH hcH hc2 hcz
  obtain ⟨W, Qq, _, _, _, _, _, i, σ, hfr, hirr, hres, hcomp, hfrob, hper, hσ, hint, hden⟩ :=
    GlobalTheory.T.exists_dvr_frobenius_lift X.E p (orderOf φ) Q φ hp hpQ hpQ2 hφ (pow_orderOf_eq_one φ)
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal W) W := by rwa [hirr.maximalIdeal_eq]
  obtain ⟨O, Kf, _, _, _, _, _, ι, j, w, eK, hfO, hι, hfin, hcO', hw, heK⟩ := GlobalTheory.T.exists_dvr_extension_embedding W Qq X.E X.K i (X.emb τ₀) p
  have hS : HidaSetting p (orderOf φ) W Qq O Kf ι σ j w :=
    ⟨hp, h5, h2, hev, hfr, hfO, hirr, hres.trans hcard, hcomp, hfrob, hper, hι, hfin, hcO', by rw [hw, map_natCast]⟩
  have hσs : ∀ (s : ℕ) (x : X.E), (σ ^ s) (i x) = i ((φ ^ s) x) := by
    intro s x
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ', pow_succ', RingAut.mul_apply, ih, hσ]; rfl
  have hcev : ∀ s : ℕ, Even s → cc ^ s = 1 := by
    rintro _ ⟨k, rfl⟩
    rw [← two_mul, pow_mul, pow_two, hc2, one_pow]
  let P : Places p O Kf :=
    { w := w, nV := N, n' := fun _ => orderOf φ, W := fun _ => W, Qq := fun _ => Qq, ι := fun _ => ι, σ := fun _ => σ,
      j := fun _ => j, setting := fun _ => hS, m := m, r := r,
      lam0 := fun v s k => (lam (γ (pos ⟨v, s⟩))).w k + c,
      dom := fun v s a b h => by simpa using (lam (γ (pos ⟨v, s⟩))).anti h }
  refine ⟨O, Kf, _, _, _, _, _, P, rfl, rfl, hN,
    { pr := fun v => primeUnder (g v) Q
      iw := fun v => i.comp (g v : X.E →+* X.E)
      eK := eK
      pos := pos.trans γ
      pr_inj := fun v v' h => hinj v v' ((hstab _).1 fun x => ?_)
      pr_ne := fun v v' h => hne v v' ((hstab _).1 fun x => ?_)
      pr_all := fun Q' => ⟨fun h => ?_, ?_⟩
      iw_int := fun v x => (intAt_primeUnder _ _ _).trans (hint _)
      iw_dense := fun v y k => ?_
      even := fun v s hs x => ?_
      odd := fun v s hs x => ?_ }, fun v s k => rfl⟩
  · rw [mul_smul, ← mem_primeUnder, ← show primeUnder (g v) Q = primeUnder (g v') Q from h, mem_primeUnder, smul_inv_smul]
  · rw [mul_smul, mul_smul, ← mem_primeUnder, ← hcO, ← mem_conjP,
      ← show primeUnder (g v) Q = conjPrime₂ (primeUnder (g v') Q) from h, mem_primeUnder, smul_inv_smul]
  · obtain ⟨a, ha⟩ := htr Q' h
    obtain ⟨v, hv | hv⟩ := hall a
    · refine ⟨v, Or.inl (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))⟩
      rw [ha, ← (hstab _).2 hv, mul_smul, inv_smul_smul]
      rfl
    · refine ⟨v, Or.inr (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))⟩
      rw [ha, ← (hstab _).2 hv, mul_smul, inv_smul_smul, mul_smul, mem_conjP, hcO]
      rfl
  · have hg : ∀ a : X.E ≃ₐ[ℚ] X.E, a • ((p : ℕ) : 𝓞 X.E) = p := fun a =>
      map_natCast (MulSemiringAction.toRingHom (X.E ≃ₐ[ℚ] X.E) (𝓞 X.E) a) p
    rintro ⟨v, rfl | rfl⟩
    · rw [mem_primeUnder, hg]; exact hpQ
    · rw [mem_conjP, map_natCast, mem_primeUnder, hg]; exact hpQ
  · obtain ⟨x, z, h⟩ := hden y k
    refine ⟨(g v)⁻¹ • x, z, Eq.trans ?_ h⟩
    exact congrArg i ((g v).apply_symm_apply _)
  · change eK (X.emb (γ (pos ⟨v, s⟩)) x) = ι ((σ ^ s.val) (i (g v x)))
    rw [hγ, heK, hσs, hpos, hcev _ hs, mul_one]
    rfl
  · change eK (X.emb (γ (pos ⟨v, s⟩)) (star x)) = ι ((σ ^ s.val) (i (g v x)))
    rw [hγ, heK, hσs, hpos, ← hcc, ← AlgEquiv.mul_apply, mul_assoc, ← pow_succ,
      hcev _ (Nat.even_add_one.2 hs), mul_one]
    rfl
end GlobalTheory.GO
