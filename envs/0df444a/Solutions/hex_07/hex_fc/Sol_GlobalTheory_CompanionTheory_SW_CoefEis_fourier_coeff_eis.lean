-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.CoefEis.fourier_coeff_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:31:21.228367+00:00
-- url     : https://prove2.me/submissions/1f04b17d-362a-43ae-a351-ee24ac5fd0d3

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_4d.hex_a2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaFunctionGrowthBoundStatement
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_0f.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScalingStatement
import Definitions.hex_1e.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionSmoothRightInvariant
import Theorems.hex_87.hex_37.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_tsum_integral_swap
import Theorems.hex_ce.hex_5a.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_tsum_cosets
import Theorems.hex_dc.hex_48.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_unfold_char
import Theorems.hex_72.hex_77.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_hasSum_integral_cosets
import Theorems.hex_dd.hex_8a.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_cosets_of_multiples
import Theorems.hex_23.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_mass_multiples
import Theorems.hex_a1.hex_b4.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_sum_places_eq_trace
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_CoefEis_Oh_mul_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_65.hex_d3.Thm_GlobalTheory_T_lattice_fundamental_domain_volume
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
import Theorems.hex_80.hex_b1.Thm_GlobalTheory_T_standard_adelic_character
import Theorems.hex_6d.hex_13.Thm_GlobalTheory_T_summable_norm_eiTerm_and_wt_mul_tsum_le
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
import Theorems.hex_73.hex_db.Thm_PI_VolStabS_HasDens_add
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefEis
namespace GlobalTheory.CompanionTheory.SW.CoefEis
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F)), lf.IsAddHaarMeasure → lf (Oh F) = 1 → ∀ ψ : AddChar (A F) ℂ, IsStdChar F ψ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ)) (P : InfinitePlace F → Matrix ι ι ℝ), QSetup M B ρ P → 3 ≤ M → ∀ φ : (ι → A F) → ℂ, SB φ → Integrable (fstar ψ (hf F) (Bf B) (muF B lf) φ) lf → Integrable (fun x : InfinitePlace F → ℝ => cG B ρ P (fun w => (x w : ℂ) + Complex.I)) → ∀ β : F, β ≠ 0 → ∀ N : ℕ, 0 < N → (∃ r : 𝓞 F, (r : F) = (N : F) * β) → (∀ x ∈ Oh F, ∀ y : A F, fstar ψ (hf F) (Bf B) (muF B lf) φ (y + (N : A F) * x) = fstar ψ (hf F) (Bf B) (muF B lf) φ y) → ∀ D : Set (InfinitePlace F → ℝ), IsAddFundamentalDomain (latR ρ N) D volume → IntegrableOn (fun x : InfinitePlace F → ℝ => eis ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w β * x w : ℝ) : ℂ))) D volume ∧ ∫ x in D, eis ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w β * x w : ℝ) : ℂ)) = ((N : ℂ) ^ Module.finrank ℚ F * ∫ y, fstar ψ (hf F) (Bf B) (muF B lf) φ y * ψ (-(algebraMap F (A F) β) * y) ∂lf) * ∫ x : InfinitePlace F → ℝ, cG B ρ P (fun w => (x w : ℂ) + Complex.I) * Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w β * x w : ℝ) : ℂ)) := by
  intro F _ _ _ _ lf hlf h1 ψ hψ ι _ _ M B ρ P hQ hM φ hφ hΦ hc β hβ N hN hNβ hper D hD
  obtain ⟨hTR, -, -, -, hρ, -, -⟩ := id hQ
  have hcount : Countable F := (Module.finBasis ℚ F).equivFun.toEquiv.injective.countable
  obtain ⟨-, hLcount, hLmem, hLD⟩ := GlobalTheory.T.lattice_fundamental_domain_volume F hTR ρ hρ N hN
  obtain ⟨hvol, horth⟩ := hLD D hD
  obtain ⟨-, -, -, -, hOopen, -, hOint, -, -, hWopen⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  obtain ⟨-, hψ'⟩ := GlobalTheory.T.standard_adelic_character F
  obtain ⟨hψ1, hψO, -⟩ := hψ' ψ hψ
  obtain ⟨C, hC⟩ := GlobalTheory.T.summable_norm_eiTerm_and_wt_mul_tsum_le F lf hlf h1 ψ hψ ι M B ρ P hQ hM φ hφ 1 one_pos
  haveI := hLcount
  haveI : lf.IsAddHaarMeasure := hlf

  set Φ := fstar ψ (hf F) (Bf B) (muF B lf) φ with hΦdef
  set c : (InfinitePlace F → ℝ) → ℂ := fun x => cG B ρ P (fun w => (x w : ℂ) + Complex.I) with hcdef
  set e : (InfinitePlace F → ℝ) → ℂ := fun x =>
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w β * x w : ℝ) : ℂ)) with hedef
  let j : F →+ (InfinitePlace F → ℝ) :=
    { toFun := fun b w => ρ w b
      map_zero' := by ext w; simp
      map_add' := fun a b => by ext w; simp }
  have hj : ∀ b w, j b w = ρ w b := fun _ _ => rfl
  have hjinj : Function.Injective j := by
    intro a b hab
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (ρ w).injective (congrFun hab w)
  set al : F →+* A F := algebraMap F (A F) with hal

  have hecont : Continuous e := by
    simp only [hedef]
    fun_prop
  have henorm : ∀ x, ‖e x‖ = 1 := by
    intro x
    simp only [hedef]
    have : -(2 * (Real.pi : ℂ) * Complex.I) * ((∑ w, ρ w β * x w : ℝ) : ℂ)
        = ((-(2 * Real.pi * ∑ w, ρ w β * x w) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have headd : ∀ x y, e (x + y) = e x * e y := by
    intro x y
    simp only [hedef, ← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  have hechar : ∀ b : F, e (-(j b)) = ψ (-(al β) * al b) := by
    intro b
    have h2 : -(al β) * al b = al (-(β * b)) := by simp [hal]
    rw [h2, hψ.2]
    simp only [hedef]
    congr 1
    have h3 : (∑ w, ρ w β * (-(j b)) w) = -((Algebra.trace ℚ F (β * b) : ℚ) : ℝ) := by
      rw [← sum_places_eq_trace F hTR ρ hρ (β * b), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [hj]
    rw [h3, map_neg]
    push_cast
    ring

  let H : AddSubgroup F := (latR ρ N).comap j
  have hHmem : ∀ b, b ∈ H ↔ ∃ r : 𝓞 F, b = (N : F) * (r : F) := by
    intro b
    rw [AddSubgroup.mem_comap, hLmem]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, hjinj ?_⟩
      rw [hr]
      rfl
    · rintro ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  have hNal : ∀ n : ℕ, al (n : F) = (n : A F) := fun n => map_natCast _ n

  have hOr : ∀ r : 𝓞 F, al (r : F) ∈ Oh F := fun r => (hOint _).2 ⟨r, rfl⟩
  have heLat : ∀ l ∈ latR ρ N, e l = 1 := by
    intro l hl
    obtain ⟨r, rfl⟩ := (hLmem l).1 hl
    obtain ⟨r0, hr0⟩ := hNβ
    have h4 : (fun w => ρ w ((N : F) * (r : F))) = -(j (-((N : F) * (r : F)))) := by
      ext w
      simp [hj]
    rw [h4, hechar]
    have h5 : -(al β) * al (-((N : F) * (r : F))) = al ((r0 * r : 𝓞 F) : F) := by
      rw [← map_neg, ← map_mul]
      congr 1
      rw [show ((r0 * r : 𝓞 F) : F) = (r0 : F) * (r : F) from map_mul (algebraMap (𝓞 F) F) r0 r, hr0]
      ring
    rw [h5]
    exact hψO _ (hOr _)
  have hap : ∀ b, ∀ h ∈ H, Φ (al (b + h)) = Φ (al b) := by
    intro b h hh
    obtain ⟨r, rfl⟩ := (hHmem h).1 hh
    have : al (b + (N : F) * (r : F)) = al b + (N : A F) * al (r : F) := by
      rw [map_add, map_mul, hNal]
    rw [this]
    exact hper _ (hOr r) _
  have hterm : ∀ (x : InfinitePlace F → ℝ) (b : F),
      eiTerm ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) b = Φ (al b) * c (x + j b) := by
    intro x b
    simp only [eiTerm, hcdef]
    congr 2
    funext w
    simp only [Pi.add_apply, hj]
    push_cast
    ring
  have hbd : ∀ x : InfinitePlace F → ℝ, Summable (fun b => ‖Φ (al b) * c (x + j b)‖) ∧
      ∑' b, ‖Φ (al b) * c (x + j b)‖ ≤ C := by
    intro x
    have h6 := hC (fun w => (x w : ℂ) + Complex.I) (fun w => by simp)
    simp only [hterm] at h6
    have h7 : wt M (fun w => (x w : ℂ) + Complex.I) = 1 := by simp [wt]
    rw [h7, one_mul] at h6
    exact h6
  have hDfin : volume D ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hDfin⟩
  set T : F → (InfinitePlace F → ℝ) → ℂ := fun b x => Φ (al b) * c (x + j b) * e x with hT
  have hTnorm : ∀ b x, ‖T b x‖ = ‖Φ (al b) * c (x + j b)‖ := by
    intro b x
    simp only [hT, norm_mul, henorm, mul_one]
  have hTmeas : ∀ b, AEStronglyMeasurable (T b) (volume.restrict D) := by
    intro b
    have h8 : AEStronglyMeasurable (fun x => c (x + j b)) volume :=
      (hc.comp_add_right (j b)).aestronglyMeasurable
    exact ((h8.const_mul _).mul hecont.aestronglyMeasurable).restrict
  obtain ⟨hInt, hSum, hEq⟩ := tsum_integral_swap F (InfinitePlace F → ℝ) (volume.restrict D) T C hTmeas
    (fun x => by simpa only [hTnorm] using (hbd x).1)
    (fun x => by simpa only [hTnorm] using (hbd x).2)
  have heInt : Integrable e (volume.restrict D) :=
    Integrable.of_bound hecont.aestronglyMeasurable 1 (ae_of_all _ fun x => (henorm x).le)
  have Heisenberg₂ : ∀ x : InfinitePlace F → ℝ,
      eis ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) * e x = φ 0 * e x + ∑' b, T b x := by
    intro x
    simp only [eis, add_mul, hT, hterm, tsum_mul_right]
  have he0 : ∫ x in D, e x = 0 := by
    have h9 := horth (-β) (neg_ne_zero.2 hβ) (by
      obtain ⟨r0, hr0⟩ := hNβ
      exact ⟨-r0, by rw [show ((-r0 : 𝓞 F) : F) = -(r0 : F) from map_neg (algebraMap (𝓞 F) F) r0, hr0]; ring⟩)
    rw [← h9]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hedef]
    congr 1
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · have : (fun x : InfinitePlace F → ℝ => eis ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) * e x)
        = fun x => φ 0 * e x + ∑' b, T b x := funext Heisenberg₂
    rw [IntegrableOn, this]
    exact (heInt.const_mul _).add hInt
  · change ∫ x in D, eis ψ lf B ρ P φ (fun w => (x w : ℂ) + Complex.I) * e x =
      ((N : ℂ) ^ Module.finrank ℚ F * ∫ y, Φ y * ψ (-(al β) * y) ∂lf) * ∫ x, c x * e x
    set Ch : ℂ := ∫ x, c x * e x with hCh
    simp only [Heisenberg₂]
    rw [integral_add (heInt.const_mul _) hInt, integral_const_mul, he0, mul_zero, zero_add, hEq,
      tsum_cosets F H _ hSum]

    let eH : H ≃ latR ρ N := Equiv.ofBijective (fun h => ⟨j h, h.2⟩) (by
      constructor
      · intro a b hab
        exact Subtype.ext (hjinj (congrArg Subtype.val hab))
      · rintro ⟨l, hl⟩
        obtain ⟨r, rfl⟩ := (hLmem l).1 hl
        exact ⟨⟨(N : F) * (r : F), (hHmem _).2 ⟨r, rfl⟩⟩, rfl⟩)
    have hcoset : ∀ q : F ⧸ H, ∑' h : H, ∫ x in D, T (q.out + (h : F)) x =
        Φ (al q.out) * e (-(j q.out)) * Ch := by
      intro q
      have h10 : ∀ h : H, ∫ x in D, T (q.out + (h : F)) x =
          Φ (al q.out) * ∫ x in D, c (x + (j q.out + ((eH h : latR ρ N) : InfinitePlace F → ℝ))) * e x := by
        intro h
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hT]
        rw [hap _ _ h.2, map_add j, mul_assoc]
        rfl
      simp only [h10]
      rw [tsum_mul_left, eH.tsum_eq (fun l : latR ρ N =>
        ∫ x in D, c (x + (j q.out + (l : InfinitePlace F → ℝ))) * e x),
        unfold_char (InfinitePlace F) (latR ρ N) D hD c e hc hecont henorm headd heLat (j q.out)]
      ring
    simp only [hcoset]
    rw [tsum_mul_right]
    congr 1

    set W : Set (A F) := {x : A F | ∃ z ∈ Oh F, x = (N : A F) * z} with hW
    obtain ⟨hcov, hdis⟩ := cosets_of_multiples F N hN H hHmem
    set G : A F → ℂ := fun y => Φ y * ψ (-(al β) * y) with hG
    have hGint : Integrable G lf := by
      refine hΦ.mono ?_ (ae_of_all _ fun y => ?_)
      · refine hΦ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
        exact hψ.1.comp (by fun_prop)
      · simp only [hG, norm_mul, hψ1, mul_one, le_refl]
    have hGper : ∀ y, ∀ w ∈ W, G (y + w) = G y := by
      rintro y w ⟨z, hz, rfl⟩
      obtain ⟨r0, hr0⟩ := hNβ
      have h11 : -(al β) * (y + (N : A F) * z) = -(al β) * y + al (-(r0 : F)) * z := by
        rw [hr0, ← hNal]
        simp only [map_neg, map_mul]
        ring
      have h12 : al (-(r0 : F)) * z ∈ Oh F := by
        rw [show -(r0 : F) = ((-r0 : 𝓞 F) : F) from (map_neg (algebraMap (𝓞 F) F) r0).symm]
        exact Oh_mul_mem F _ _ (hOr _) hz
      simp only [hG]
      rw [hper z hz y, h11, AddChar.map_add_eq_mul, hψO _ h12, mul_one]
    haveI : Countable (F ⧸ H) := Function.Surjective.countable (f := fun b : F => (b : F ⧸ H))
      (fun q => ⟨q.out, QuotientAddGroup.out_eq' q⟩)
    have hsum := hasSum_integral_cosets (A F) (F ⧸ H) lf (fun q => al q.out) W (hWopen N hN) hcov hdis G hGint hGper
    have h13 : ∀ q : F ⧸ H, G (al q.out) = Φ (al q.out) * e (-(j q.out)) := by
      intro q
      simp only [hG, hechar]
    have h14 := hsum.tsum_eq
    simp only [h13] at h14
    rw [tsum_mul_left] at h14
    rw [← h14, ← mul_assoc]
    have h15 := mass_multiples F lf hlf h1 N hN
    have h16 : (((N : ℂ) ^ Module.finrank ℚ F) * (((lf W).toReal : ℝ) : ℂ)) = 1 := by
      rw [mul_comm]
      exact_mod_cast h15
    rw [h16, one_mul]
end GlobalTheory.CompanionTheory.SW.CoefEis
