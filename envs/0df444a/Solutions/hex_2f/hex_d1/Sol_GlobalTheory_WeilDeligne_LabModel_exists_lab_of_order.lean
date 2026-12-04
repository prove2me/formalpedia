-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.LabModel.exists_lab_of_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:11:41.321814+00:00
-- url     : https://prove2.me/submissions/00093c8c-d426-4991-b6b0-8d4633148418

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Theorems.hex_3e.hex_f2.Thm_GlobalTheory_WeilDeligne_LabModel_kummer_apply
import Theorems.hex_17.hex_29.Thm_GlobalTheory_WeilDeligne_LabModel_kummer_eq_one_iff
import Theorems.hex_0b.hex_9a.Thm_GlobalTheory_WeilDeligne_LabModel_isSmooth_kummer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_42.Thm_GlobalTheory_InertiaMovesRoot_exists_mem_Ine_apply_ne
import Theorems.hex_23.hex_cd.Thm_GlobalTheory_WeilDeligne_IsSmooth_eq_one_of_tameGenAt
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_fc.hex_70.Thm_GlobalTheory_WeilDeligne_mem_Wild
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LabModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.WeilDeligne.LabModel
theorem _root_.solution {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ : G E Ω}
    (H : TeichmullerInertiaLabelCondition A w τ γ) (hγ : TameGenAt A γ) {l : ℕ} (hp : l.Prime) (hl : l ∣ g - 1) :
    ∃ (χ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (hχ' : IsSmooth χ⁻¹) (c : ZMod g), orderOf c = l ∧
      WD.lab τ γ (WD.lpOfChar h χ hχ) = X - C c ∧
      WD.lab τ γ (WD.lpOfChar h χ⁻¹ hχ') = X - C c⁻¹ := by
  have hg : g.Prime := Fact.out
  have hg2 := hg.two_le
  have hw : normV w = g := H.1
  have hlg : l.Coprime g := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hg).2 fun hd => ?_)
    have := Nat.le_of_dvd (by omega) (hd.trans hl)
    omega
  obtain ⟨ϖ, h1, h2⟩ : ∃ ϖ : 𝓞 E, ϖ ∈ w.asIdeal ∧ ϖ ∉ w.asIdeal ^ 2 := by
    obtain ⟨ϖ, hϖ1, hϖ2⟩ :=
      SetLike.exists_of_lt (Ideal.pow_succ_lt_pow w.ne_bot 1)
    exact ⟨ϖ, by simpa using hϖ1, by simpa using hϖ2⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω (ϖ : E)) hp.pos
  have hϖ0 : (ϖ : E) ≠ 0 := by
    intro e
    apply h2
    have : ϖ = 0 := by exact_mod_cast e
    rw [this]
    exact Ideal.zero_mem _
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, eq_comm, map_eq_zero] at hx
    exact hϖ0 hx
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  letI : Algebra E ℂ := φ.toAlgebra
  have : Algebra.IsAlgebraic E Ω := IsAlgClosure.isAlgebraic
  let ι : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[E] ℂ).toRingHom
  have hχ : IsSmooth (kummer h hw hl ι hx0 hx) := isSmooth_kummer h hw hl ι hx0 hx
  have hχ' : IsSmooth (kummer h hw hl ι hx0 hx)⁻¹ := by
    unfold IsSmooth at hχ ⊢
    simpa using hχ
  have hσx : ∀ σ : Weil h, ((σ : G E Ω) x) ^ l = x ^ l := fun σ => by
    rw [← map_pow, hx, AlgEquiv.commutes]
  have htame : ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → kummer h hw hl ι hx0 hx σ = 1 := by
    intro σ hσ
    rw [kummer_eq_one_iff]
    have hq : (σ : G E Ω) x / x = 1 := by
      refine eq_one_of_cong h hw hlg (by rw [div_pow, hσx σ, div_self (pow_ne_zero _ hx0)]) ?_
      exact (mem_Wild.mp hσ) x hx0
    exact (div_eq_one_iff_eq hx0).mp hq
  have htame' : ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → (kummer h hw hl ι hx0 hx)⁻¹ σ = 1 :=
    fun σ hσ => by rw [MonoidHom.inv_apply, htame σ hσ, inv_one]
  have hγW : γ ∈ Weil h := Ine_le_Weil h H.2.1
  have hγx : kummer h hw hl ι hx0 hx ⟨γ, hγW⟩ ≠ 1 := by
    intro hc
    obtain ⟨σ0, hσ0I, hσ0x⟩ :=
      GlobalTheory.InertiaMovesRoot.exists_mem_Ine_apply_ne E Ω A w h l hp ϖ h1 h2 x hx
    have := IsSmooth.eq_one_of_tameGenAt hχ hγ hc htame ⟨σ0, hσ0I⟩
    rw [kummer_eq_one_iff, coe_ineIncl] at this
    exact hσ0x this
  have htχ : WD.tame (WD.lpOfChar h _ hχ) := by
    unfold WD.lpOfChar
    rw [WD.tame_mk]
    unfold WDRep.Tame WDRep.ofChars
    intro σ hσ
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [diagEnd_apply, htame σ hσ]
  have hd : WD.lpDim (WD.lpOfChar h _ hχ) = 1 := by
    unfold WD.lpOfChar WD.lpDim WD.mk WD.std
    simp
  have hdeg : (WD.lab τ γ (WD.lpOfChar h _ hχ)).natDegree = 1 := by
    rw [(WD.natDegree_lab_eq_iff H _).mpr htχ, hd]
  obtain ⟨c, hf⟩ : ∃ c : ZMod g, WD.lab τ γ (WD.lpOfChar h _ hχ) = X - C c :=
    ⟨-(WD.lab τ γ (WD.lpOfChar h _ hχ)).coeff 0, by
      conv_lhs => rw [(WD.lab_monic τ γ _).eq_X_add_C hdeg]
      simp [sub_eq_add_neg]⟩
  have hc := (WD.lab_lpOfChar_eq_iff H hχ htame c).mp hf
  have hζ : ((kummer h hw hl ι hx0 hx ⟨γ, hγW⟩ : ℂˣ) : ℂ) ^ l = 1 := by
    rw [kummer_apply, ← map_pow, div_pow, hσx, div_self (pow_ne_zero _ hx0), map_one]
  have hτinj := IsTeich.injective H.2.2
  have halg := (algebraMap (ZMod g) (Fbar g)).injective
  have hcl : c ^ l = 1 := by
    apply halg
    apply hτinj
    rw [map_pow, map_pow, hc, hζ, map_one, map_one]
  have hc1 : c ≠ 1 := by
    rintro rfl
    rw [map_one, map_one] at hc
    exact hγx (Units.val_eq_one.mp hc.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hcl
    exact zero_ne_one hcl
  have : Fact l.Prime := ⟨hp⟩
  have hinv : τ (algebraMap (ZMod g) (Fbar g) c⁻¹) =
      (((kummer h hw hl ι hx0 hx)⁻¹ ⟨γ, hγW⟩ : ℂˣ) : ℂ) := by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← hc, map_inv₀]
    have ha : algebraMap (ZMod g) (Fbar g) c ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ ha, map_one])
  exact ⟨_, hχ, hχ', c, orderOf_eq_prime hcl hc1, hf,
    (WD.lab_lpOfChar_eq_iff H hχ' htame' c⁻¹).mpr hinv⟩
end GlobalTheory.WeilDeligne.LabModel
