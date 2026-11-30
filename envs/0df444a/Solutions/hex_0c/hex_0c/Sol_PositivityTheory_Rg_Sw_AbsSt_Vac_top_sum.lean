-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.top_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:26.170511+00:00
-- url     : https://prove2.me/submissions/f06acd8b-48d9-48b8-a66d-887a1b01c411

import Mathlib
import Definitions.hex_1e.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TopSing
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Theorems.hex_c8.hex_5b.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_spherical_section_ne_zero
import Theorems.hex_f0.hex_7b.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_arg
import Theorems.hex_6e.hex_e5.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_hz_translate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
import Theorems.hex_57.hex_be.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_weight_factor
import Theorems.hex_68.hex_25.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_hz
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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


section
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0}
  {sec I : PX m n →ₗ[ℂ] (G → ℂ)} {Λ : Set ((G → ℂ) → ℂ)}
private theorem integrable_integral_mul_of_continuous_uncurry [MeasurableSpace (KR n)] [BorelSpace (KR n)] [CompactSpace (KR n)]
    (μ : Measure (KR n)) [IsFiniteMeasure μ] (hD : CayleyBlocksInvertible) {ψ : (Fin n → Fin n → ℝ) → ℂ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) (Φ : KR n → (Fin n → Fin n → ℝ) → ℂ) (hΦ : Continuous (Function.uncurry Φ)) :
    (∀ k : KR n, Integrable (fun x => Φ k x * ψ x)) ∧
    Continuous (fun k : KR n => ∫ x, Φ k x * ψ x) ∧
    Integrable (fun k : KR n => (F0 p q e (k : GR n))⁻¹ * ∫ x, Φ k x * ψ x) μ := by
  have hint : ∀ k : KR n, Integrable (fun x => Φ k x * ψ x) := fun k =>
    ((hΦ.comp (Continuous.prodMk continuous_const continuous_id)).mul hψc).integrable_of_hasCompactSupport
      hψs.mul_left
  have hcont : Continuous (fun k : KR n => ∫ x, Φ k x * ψ x) := by
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Fin n → Fin n → ℝ)))
      (f := fun k x => Φ k x * ψ x) (hΦ.mul (hψc.comp continuous_snd)) hψs.isCompact
    refine h.congr fun k => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨hint, hcont, ?_⟩
  have hF0 : Continuous (fun k : KR n => (F0 p q e (k : GR n))⁻¹) :=
    ((continuous_weight_factor hD p q e).comp continuous_subtype_val).inv₀ fun k => spherical_section_ne_zero hD p q e _
  exact (hF0.mul hcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end PositivityTheory.Rg.Sw.AbsSt.Vac
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0}
  {sec I : PX m n →ₗ[ℂ] (G → ℂ)} {Λ : Set ((G → ℂ) → ℂ)}
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution [MeasurableSpace (KR n)] [BorelSpace (KR n)] [CompactSpace (KR n)] (μ : Measure (KR n))
    [IsFiniteMeasure μ] (hL : LocData ε c t p q e sL ρ) (hG : GlobData ε c sL ρ G Pp Γ ι s₀ Ht sec I Λ) (hD : CayleyBlocksInvertible)
    (hιc : Continuous ι) {a b : GR n} {nb : (Fin n → Fin n → ℝ) → GR n} (hnbc : Continuous nb)
    {ψ : (Fin n → Fin n → ℝ) → ℂ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) {cz : ℂ → ℂ}
    (hceig : ∀ (w : ℂ) (y : GR n), ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * (∫ x, ((hLoc (y * (k : GR n) * a * nb x * b) : ℂ) ^ w *
        F0 p q e (y * (k : GR n) * a * nb x * b)) * ψ x) ∂μ = cz w * ((hLoc y : ℂ) ^ w * F0 p q e y))
    (z : ℂ) (hmaj : ∀ C : Set G, IsCompact C → ∃ u : GlobalTheory.Eis.Cosets Pp Γ → ℝ, Summable u ∧ ∀ g ∈ C, ∀ j,
        ‖GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) g j‖ ≤ u j) (g : G) :
    Top μ ι p q e a b nb ψ (fun x => GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z) x) g =
      cz (z - s₀) * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z) g := by
  classical
  have hK : IsCompact (tsupport ψ) := hψs
  have hw : Continuous (fun y : KR n × (Fin n → Fin n → ℝ) => ((y.1 : GR n) * a * nb y.2 * b)) :=
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hnbc.comp continuous_snd)).mul
      continuous_const
  have harg := continuous_arg (a := a) (b := b) hιc hnbc g
  have hC : IsCompact (insert g ((fun y : KR n × (Fin n → Fin n → ℝ) =>
      g * ι ((y.1 : GR n) * a * nb y.2 * b)) '' (univ ×ˢ tsupport ψ))) :=
    ((isCompact_univ.prod hK).image harg).insert g
  obtain ⟨u, hu, hub⟩ := hmaj _ hC
  haveI : Countable (Function.support u) := hu.countable_support.to_subtype
  have hmemC : ∀ (k : KR n) (x : Fin n → Fin n → ℝ), x ∈ tsupport ψ →
      g * ι ((k : GR n) * a * nb x * b) ∈ insert g ((fun y : KR n × (Fin n → Fin n → ℝ) =>
        g * ι ((y.1 : GR n) * a * nb y.2 * b)) '' (univ ×ˢ tsupport ψ)) :=
    fun k x hx => mem_insert_of_mem _ ⟨(k, x), ⟨mem_univ _, hx⟩, rfl⟩
  have hsumS : ∀ g' ∈ insert g ((fun y : KR n × (Fin n → Fin n → ℝ) =>
        g * ι ((y.1 : GR n) * a * nb y.2 * b)) '' (univ ×ˢ tsupport ψ)),
      GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z) g' =
        ∑' j : Function.support u, GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) g' j := by
    intro g' hg'
    refine (tsum_subtype_eq_of_support_subset fun j hj => ?_).symm
    by_contra h
    have h2 := hub g' hg' j
    rw [Function.notMem_support.mp h] at h2
    exact hj (norm_le_zero_iff.mp h2)
  have hterm : ∀ j : GlobalTheory.Eis.Cosets Pp Γ, Continuous (Function.uncurry fun (k : KR n) (x : Fin n → Fin n → ℝ) =>
      GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j) := by
    intro j
    refine ((continuous_hz_translate hL hG hD z (((Quotient.out j : Γ) : G) * g)).comp hw).congr ?_
    rintro ⟨k, x⟩
    simp only [GlobalTheory.Eis.term, Function.comp_apply, Function.uncurry_apply_pair, mul_assoc]
  have hbd : ∀ (j : GlobalTheory.Eis.Cosets Pp Γ) (k : KR n) (x : Fin n → Fin n → ℝ),
      ‖GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x‖ ≤ u j * ‖ψ x‖ := by
    intro j k x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (hub _ (hmemC k x hx) j) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hI := fun j : Function.support u => integrable_integral_mul_of_continuous_uncurry (p := p) (q := q) (e := e) μ hD hψc hψs
    (fun (k : KR n) (x : Fin n → Fin n → ℝ) =>
      GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j) (hterm j)
  have hψi : Integrable (fun x => ‖ψ x‖) := hψc.norm.integrable_of_hasCompactSupport hψs.norm
  have hIb : ∀ (j : Function.support u) (k : KR n),
      ∫ x, ‖GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x‖ ≤
        u j * ∫ x, ‖ψ x‖ := by
    intro j k
    rw [← integral_const_mul]
    exact integral_mono ((hI j).1 k).norm (hψi.const_mul _) fun x => hbd j k x
  have hin : ∀ k : KR n,
      (F0 p q e (k : GR n))⁻¹ * ∫ x, GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) * ψ x =
        ∑' j : Function.support u, (F0 p q e (k : GR n))⁻¹ *
          ∫ x, GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x := by
    intro k
    have hpt : ∀ x, GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) * ψ x =
        ∑' j : Function.support u, GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x := by
      intro x
      rw [tsum_mul_right]
      by_cases hx : x ∈ tsupport ψ
      · rw [hsumS _ (hmemC k x hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [tsum_mul_left]
    congr 1
    simp_rw [hpt]
    refine (integral_tsum_of_summable_integral_norm (fun j => (hI j).1 k) ?_).symm
    exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => hIb j k)
      ((hu.subtype _).mul_right _)
  obtain ⟨M, hM⟩ : ∃ M, ∀ k : KR n, ‖(F0 p q e (k : GR n))⁻¹‖ ≤ M := by
    have hF0 : Continuous (fun k : KR n => (F0 p q e (k : GR n))⁻¹) :=
      ((continuous_weight_factor hD p q e).comp continuous_subtype_val).inv₀ fun k => spherical_section_ne_zero hD p q e _
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF0.continuousOn
    exact ⟨M, fun k => hM k (mem_univ _)⟩
  have hj : ∀ j : Function.support u, ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ *
      (∫ x, GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x) ∂μ =
        cz (z - s₀) * GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) g j := by
    intro j
    have h := top_hz (a := a) (b := b) (nb := nb) (ψ := ψ) μ hL hG hceig z
      (((Quotient.out (j : GlobalTheory.Eis.Cosets Pp Γ) : Γ) : G) * g)
    unfold Top at h
    simp only [GlobalTheory.Eis.term, mul_assoc] at h ⊢
    exact h
  unfold Top
  simp only [hin]
  rw [← integral_tsum_of_summable_integral_norm (fun j => (hI j).2.2)]
  · simp only [hj, tsum_mul_left]
    rw [hsumS g (mem_insert _ _)]
  · refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun k => norm_nonneg _) (fun j => ?_)
      ((((hu.subtype _).mul_right (∫ x, ‖ψ x‖)).mul_left M).mul_right (∫ k : KR n, (1 : ℝ) ∂μ))
    calc ∫ k, ‖(F0 p q e (k : GR n))⁻¹ *
          ∫ x, GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ z) (g * ι ((k : GR n) * a * nb x * b)) j * ψ x‖ ∂μ
        ≤ ∫ k : KR n, M * (u j * ∫ x, ‖ψ x‖) * 1 ∂μ := by
          refine integral_mono (hI j).2.2.norm (integrable_const _) fun k => ?_
          rw [norm_mul, mul_one]
          exact mul_le_mul (hM k) ((norm_integral_le_integral_norm _).trans (hIb j k)) (norm_nonneg _)
            ((norm_nonneg _).trans (hM k))
      _ = M * (u j * ∫ x, ‖ψ x‖) * ∫ k : KR n, (1 : ℝ) ∂μ := integral_const_mul _ _
end PositivityTheory.Rg.Sw.AbsSt.Vac
