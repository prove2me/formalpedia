-- Prove2me | solution 1 for GlobalTheory.GaugeBoundedDenom.pow_mul_const_dmonOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:09:19.385656+00:00
-- url     : https://prove2.me/submissions/13670122-6afd-4b45-8b63-b7ddf257ae91

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_55.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SigCancel
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartCanonGaugeCongr
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Definitions.hex_cd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCanonGaugeNabValBoundedDenom
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_e7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_Sym_GoodPair_iter
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_53.hex_be.Thm_GlobalTheory_GaugeInt_dof_int
import Theorems.hex_35.hex_c9.Thm_GlobalTheory_GaugeInt_int_C
import Theorems.hex_7f.hex_e0.Thm_GlobalTheory_GaugeInt_int_const
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_8e.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dofD_apply
import Theorems.hex_03.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_C_mul
import Theorems.hex_fc.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_add
import Theorems.hex_62.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_TB_GE_dof_mul
import Theorems.hex_f6.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_cons
import Theorems.hex_d4.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_nil
import Theorems.hex_b7.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_degree_eq_sum
import Theorems.hex_94.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_dof_expS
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
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeBoundedDenom
variable {R k : Type} [CommRing R] [CommRing k] [Algebra ℚ k] {φ : R →+* k} {d : ℕ}
namespace GlobalTheory.GaugeBoundedDenom
theorem _root_.solution {F : Pt k 2 d} (iF : IP φ F) {ι : Type} [Fintype ι] (U : ι → Fin d → k)
    (hu : ∀ l i, U l i ∈ φ.range) (δ : k) (hδ : δ ∈ φ.range) (q : PS k 1 d) (q0 : constantCoeff q = 0)
    (q1 : ∀ l, constantCoeff (Dof F (U l) q) = 0)
    (q2 : ∀ l l', C δ * Dof F (U l) (Dof F (U l') q) ∈ IntS φ 1 d) (m : ℕ) (f : PS k 1 d)
    (hf : f ∈ IntS φ 1 d) (α : ι →₀ ℕ) :
    δ ^ α.degree * constantCoeff (DmonOf F U α (f * FB.expS k ((m : k) • q))) ∈ φ.range := by
  let M : Subring (PS k 1 d) :=
    Subring.closure ((IntS φ 1 d : Set (PS k 1 d)) ∪ Set.range fun l => C δ * Dof F (U l) q)
  have hI : ∀ g ∈ IntS φ 1 d, g ∈ M := fun g hg => Subring.subset_closure (Or.inl hg)
  have hp : ∀ l, C δ * Dof F (U l) q ∈ M := fun l => Subring.subset_closure (Or.inr ⟨l, rfl⟩)
  have hc : ∀ g ∈ M, constantCoeff g ∈ φ.range := by
    intro g hg
    have : M ≤ φ.range.comap (constantCoeff (σ := Fin 1 × Fin d) (R := k)) := by
      refine Subring.closure_le.2 ?_
      rintro x (hx | ⟨l, rfl⟩)
      · exact int_const hx
      · show constantCoeff (C δ * Dof F (U l) q) ∈ φ.range
        rw [map_mul, q1, mul_zero]
        exact zero_mem _
    exact this hg
  have hD : ∀ l, ∀ g ∈ M, C δ * Dof F (U l) g ∈ M := by
    intro l g hg
    induction hg using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨l', rfl⟩
      · exact hI _ (mul_mem (int_C hδ) (dof_int iF (hu l) hx))
      · rw [GE.dof_C_mul]
        exact hI _ (mul_mem (int_C hδ) (q2 l l'))
    | zero => simp [Dof]
    | one => simp [Dof]
    | add x y _ _ hx hy => rw [GE.dof_add, mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [← GE.dofD_apply, map_neg, GE.dofD_apply, mul_neg]; exact neg_mem hx
    | mul x y h1 h2 hx hy =>
      have := add_mem (mul_mem hx h2) (mul_mem h1 hy)
      convert this using 1
      rw [GE.dof_mul]
      ring
  have hmq : constantCoeff ((m : k) • q) = 0 := by rw [smul_eq_C_mul, map_mul, q0, mul_zero]
  let P : ℕ → PS k 1 d → Prop := fun n x => ∃ g ∈ M, C δ ^ n * x = g * FB.expS k ((m : k) • q)
  have step : ∀ l n x, P n x → P (n + 1) (Dof F (U l) x) := by
    rintro l n x ⟨g, hg, e⟩
    refine ⟨C δ * Dof F (U l) g + g * (m : PS k 1 d) * (C δ * Dof F (U l) q),
      add_mem (hD l g hg) (mul_mem (mul_mem hg (natCast_mem M m)) (hp l)), ?_⟩
    have e' := congrArg (Dof F (U l)) e
    rw [← map_pow, GE.dof_C_mul, GE.dof_mul, Nab.dof_expS F _ hmq] at e'
    have e2 : Dof F (U l) ((m : k) • q) = (m : PS k 1 d) * Dof F (U l) q := by
      rw [smul_eq_C_mul, GE.dof_C_mul, map_natCast]
    rw [e2, map_pow] at e'
    rw [pow_succ', mul_assoc, e']
    ring
  have iter : ∀ l (j : ℕ) n x, P n x → P (j + n) ((Dof F (U l))^[j] x) := by
    intro l j n x hx
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Function.iterate_succ_apply', add_right_comm]
      exact step l _ _ ih
  have fold : ∀ L : List ι, P (L.map α).sum
      (L.foldr (fun l g => (Dof F (U l))^[α l] g) (f * FB.expS k ((m : k) • q))) := by
    intro L
    induction L with
    | nil => exact ⟨f, hI f hf, by simp⟩
    | cons a L ih => exact iter a _ _ _ ih
  obtain ⟨g, hg, e⟩ := fold (Finset.univ : Finset ι).toList
  have e' := congrArg constantCoeff e
  have hE : constantCoeff (FB.expS k ((m : k) • q)) = 1 := by
    unfold FB.expS
    rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hmq),
      finsum_eq_single _ 0]
    · simp
    · intro j hj
      rw [map_pow, hmq, zero_pow hj, smul_zero]
  rw [map_mul, map_mul, map_pow, constantCoeff_C, Finset.sum_map_toList, hE, mul_one] at e'
  rw [Finsupp.degree_eq_sum, DmonOf, e']
  exact hc g hg
end GlobalTheory.GaugeBoundedDenom
