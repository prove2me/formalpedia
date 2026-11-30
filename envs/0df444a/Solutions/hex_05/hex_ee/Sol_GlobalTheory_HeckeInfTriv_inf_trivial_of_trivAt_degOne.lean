-- Prove2me | solution 1 for GlobalTheory.HeckeInfTriv.inf_trivial_of_trivAt_degOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:48:08.085256+00:00
-- url     : https://prove2.me/submissions/8b8de607-0874-457b-b98b-521064d29e98

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharConstOnTranslatesTrivialStatement
import Definitions.hex_47.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsResidueClassNearRealEmbeddingsStatement
import Definitions.hex_fe.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueDegreeOneOfLinearMemStatement
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorizationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticExistsIntegralGeneratorCommonDenominatoStatement
import Definitions.hex_4f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfinitePlaceEqOfEmbeddingCompAlgebraMapEqStatement
import Definitions.hex_40.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImEmbeddingNeZeroOfNotMemRangeOfTotallyRealQuadrStatement
import Definitions.hex_47.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharInfTrivialOfTrivAtDegOne
import Theorems.hex_83.hex_42.Thm_GlobalTheory_HeckeInfTriv_continuous_infIdele
import Theorems.hex_12.hex_92.Thm_GlobalTheory_HeckeInfTriv_continuous_infUnit
import Theorems.hex_82.hex_f2.Thm_GlobalTheory_HeckeInfTriv_infUnit_emb
import Theorems.hex_93.hex_87.Thm_GlobalTheory_HeckeInfTriv_infUnit_surj
import Theorems.hex_ee.hex_82.Thm_GlobalTheory_HeckeInfTriv_finPart_diag_val
import Theorems.hex_44.hex_96.Thm_GlobalTheory_HeckeInfTriv_val_coe
import Theorems.hex_08.hex_79.Thm_GlobalTheory_HeckeInfTriv_loc_unit
import Theorems.hex_91.hex_3a.Thm_GlobalTheory_HeckeInfTriv_coe_algebraMap
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_48.hex_c3.Thm_GlobalTheory_HeckeSplit_finPart_infIdele
import Theorems.hex_e7.hex_db.Thm_GlobalTheory_HeckeSplit_finPart_localIdele
import Theorems.hex_06.hex_db.Thm_GlobalTheory_HeckeSplit_infPart_infIdele
import Theorems.hex_cf.hex_22.Thm_GlobalTheory_HeckeSplit_infPart_localIdele
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_85.hex_6f.Thm_GlobalTheory_T_continuous_ideleChar_local_factorization
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_T_eq_one_of_continuous_char_const_on_translates
import Theorems.hex_e9.hex_27.Thm_GlobalTheory_T_exists_integral_generator_common_denom_of_isQuadratic
import Theorems.hex_9f.hex_a4.Thm_GlobalTheory_T_exists_residueClass_near_real_embeddings
import Theorems.hex_d0.hex_0a.Thm_GlobalTheory_T_im_embedding_ne_zero_of_not_mem_range_algebraMap
import Theorems.hex_3c.hex_b6.Thm_P2M_GlobalTheory_T_infinitePlace_eq_of_embedding_comp_algebraMap_eq__ff80c58c0d7b
import Theorems.hex_43.hex_2d.Thm_P2M_GlobalTheory_T_residue_degree_one_of_linear_mem__c7226ed25061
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
attribute [local simp] GlobalTheory.HeckeSplit.finPart_infIdele
attribute [local simp] GlobalTheory.HeckeSplit.finPart_localIdele
attribute [local simp] GlobalTheory.HeckeSplit.infPart_infIdele
attribute [local simp] GlobalTheory.HeckeSplit.infPart_localIdele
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
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit NumberField.mixedEmbedding
open GlobalTheory GlobalTheory.HeckeInfTriv
namespace GlobalTheory.HeckeInfTriv
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (χ : Ideles E →* ℂˣ), IsHeckeChar E χ → (∀ᶠ w in Filter.cofinite, DegOne F w → TrivAt χ w) → ∀ x : (InfiniteAdeleRing E)ˣ, χ (infIdele E x) = 1 := by
  intro F E _ _ _ _ _ _ _ _ χ hχ hdeg
  classical
  obtain ⟨hunr, hcond, hfact⟩ := GlobalTheory.T.continuous_ideleChar_local_factorization E χ hχ.1
  obtain ⟨θ, hθF, D, hD0, hDspan⟩ := GlobalTheory.T.exists_integral_generator_common_denom_of_isQuadratic F E
  have hθ0 : (θ : E) ≠ 0 := fun h => hθF ⟨0, by rw [h, map_zero]⟩
  have hθ0' : θ ≠ 0 := fun h => hθ0 (by rw [h]; rfl)
  have hD0' : algebraMap (𝓞 F) (𝓞 E) D ≠ 0 := by
    intro h
    apply hD0
    have h1 : algebraMap F E (D : F) = 0 := by rw [← coe_algebraMap, h]; rfl
    exact_mod_cast (map_eq_zero_iff _ (algebraMap F E).injective).1 h1
  set e0 : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) D * θ with he0
  have he0ne : e0 ≠ 0 := mul_ne_zero hD0' hθ0'
  have hfin : Set.Finite ({v | ¬ UnrAt χ v} ∪ {v | ¬ (DegOne F v → TrivAt χ v)} ∪
      {v : HeightOneSpectrum (𝓞 E) | e0 ∈ v.asIdeal}) := by
    refine ((Filter.eventually_cofinite.1 hunr).union (Filter.eventually_cofinite.1 hdeg)).union ?_
    refine (Ideal.finite_factors (I := Ideal.span {e0}) ?_).subset fun v hv => ?_
    · rwa [ne_eq, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
  set S := hfin.toFinset with hS
  have hnotS : ∀ v, v ∉ S → UnrAt χ v ∧ (DegOne F v → TrivAt χ v) ∧ e0 ∉ v.asIdeal := by
    intro v hv
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩
  choose n hn using hcond
  have hπ : ∀ v : HeightOneSpectrum (𝓞 E), ∃ π : 𝓞 E, π ∈ v.asIdeal ∧ π ≠ 0 := fun v =>
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  choose π hπv hπ0 using hπ
  set P : 𝓞 E := ∏ v ∈ S, π v ^ n v with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ0 v)
  set m : Ideal (𝓞 F) := (Ideal.span {θ * P}).comap (algebraMap (𝓞 F) (𝓞 E)) with hm
  have hm0 : m ≠ ⊥ := Ideal.comap_ne_bot_of_integral_mem (mul_ne_zero hθ0' hP0)
    (Ideal.mem_span_singleton_self _) (Algebra.IsIntegral.isIntegral _)
  obtain ⟨C, hC⟩ := GlobalTheory.T.exists_residueClass_near_real_embeddings F m 0 hm0
  set t : Eˣ := Units.mk0 (θ : E) hθ0 with ht
  have hxb : ∀ b : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) b + θ : 𝓞 E) : E) ≠ 0 := by
    intro b h
    apply hθF
    refine ⟨-(b : F), ?_⟩
    have h1 : ((algebraMap (𝓞 F) (𝓞 E) b : 𝓞 E) : E) + (θ : E) = 0 := by exact_mod_cast h
    rw [coe_algebraMap] at h1
    rw [map_neg]
    linear_combination -h1
  set xb : 𝓞 F → Eˣ := fun b => Units.mk0 _ (hxb b) with hxbdef
  have key : ∀ b ∈ m, χ (infIdele E (infPart E (diagUnits E (xb b)))) =
      χ (infIdele E (infPart E (diagUnits E t))) := by
    intro b hb
    have hloc : ∀ v, χ (localIdele E v (finPart E v (diagUnits E (xb b * t⁻¹)))) = 1 := by
      intro v
      by_cases hvS : v ∈ S
      · apply hn v
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hb)
        have h2 : algebraMap (𝓞 F) (𝓞 E) b + θ = (r * P + 1) * θ := by rw [← hr]; ring
        have h3 : ((algebraMap (𝓞 F) (𝓞 E) b + θ : 𝓞 E) : E) = ((r * P : 𝓞 E) : E) * (θ : E) + (θ : E) := by
          rw [h2]; push_cast; ring
        have hq1 : ((xb b * t⁻¹ : Eˣ) : E) - 1 = ((r * P : 𝓞 E) : E) := by
          simp only [hxbdef, ht, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          rw [h3]
          field_simp
          ring
        rw [finPart_diag_val, ← map_one (algebraMap E (v.adicCompletion E)), ← map_sub, hq1, val_coe,
          v.intValuation_le_pow_iff_mem]
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun w => π w ^ n w) hvS
        exact Ideal.mul_mem_left _ _ (by rw [hP, hc]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hπv v) _))
      · obtain ⟨hu, hd, he0v⟩ := hnotS v hvS
        simp only [map_mul, map_inv]
        have htv : χ (localIdele E v (finPart E v (diagUnits E t))) = 1 :=
          loc_unit χ v t θ rfl (fun h => he0v (Ideal.mul_mem_left _ _ h)) hu
        rw [htv, inv_one, mul_one]
        by_cases hmem : algebraMap (𝓞 F) (𝓞 E) b + θ ∈ v.asIdeal
        · haveI := v.isPrime
          haveI := v.isMaximal
          have hdeg1 : DegOne F v := GlobalTheory.T.residue_degree_one_of_linear_mem' (𝓞 F) (𝓞 E) v.asIdeal θ D b 1
            (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal v.asIdeal) hDspan
            (fun h => he0v (Ideal.mul_mem_right _ _ h))
            (by rw [map_one]; exact fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h))
            (by rwa [map_one, one_mul])
          exact hd hdeg1 _
        · exact loc_unit χ v (xb b) _ rfl hmem hu
    have hdq := hfact (diagUnits E (xb b * t⁻¹)) S (fun v _ => hloc v)
    rw [hχ.2, Finset.prod_eq_one (fun v _ => hloc v), mul_one] at hdq
    simp only [map_mul, map_inv] at hdq
    exact mul_inv_eq_one.1 hdq.symm

  have hreal : ∀ i : {w : InfinitePlace E // w.IsComplex},
      ComplexEmbedding.IsReal (i.1.embedding.comp (algebraMap F E)) := fun i =>
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  set τ : {w : InfinitePlace E // w.IsComplex} → (F →+* ℝ) := fun i => (hreal i).embedding with hτ
  have hτapp : ∀ i (a : F), ((τ i a : ℝ) : ℂ) = i.1.embedding (algebraMap F E a) := fun i a =>
    (hreal i).coe_embedding_apply a
  have hτinj : ∀ {j i : {w : InfinitePlace E // w.IsComplex}}, τ j = τ i → j = i := by
    intro j i h
    apply Subtype.ext
    apply GlobalTheory.T.infinitePlace_eq_of_embedding_comp_algebraMap_eq' F E
    ext a
    simp only [RingHom.comp_apply]
    rw [← hτapp, ← hτapp, h]
  set ψ : ({w : InfinitePlace E // w.IsComplex} → ℂˣ) →* ℂˣ := (χ.comp (infIdele E)).comp (infUnit E) with hψ
  have hψc : Continuous ψ := hχ.1.comp ((continuous_infIdele E).comp (continuous_infUnit E))
  set T : Set ({w : InfinitePlace E // w.IsComplex} → ℝ) := {y | ∃ b ∈ m, y = fun i => τ i (b : F)} with hT
  have hψ1 := GlobalTheory.T.eq_one_of_continuous_char_const_on_translates {w : InfinitePlace E // w.IsComplex} ψ (fun i => i.1.embedding (θ : E)) T (max C 0)
    (χ (infIdele E (infPart E (diagUnits E t)))) hψc (fun i => GlobalTheory.T.im_embedding_ne_zero_of_not_mem_range_algebraMap F E i.1 θ hθF) ?_ ?_
  · intro x
    obtain ⟨z, rfl⟩ := infUnit_surj E x
    have := DFunLike.congr_fun hψ1 z
    simpa [hψ] using this
  · intro y
    let y' : (F →+* ℝ) → ℝ := fun τ' => if h : ∃ i, τ i = τ' then y h.choose else 0
    obtain ⟨b, hb, hbC⟩ := hC y'
    refine ⟨fun i => τ i (b : F), ⟨b, by simpa using hb, rfl⟩, ?_⟩
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    have hy' : y' (τ i) = y i := by
      have h : ∃ j, τ j = τ i := ⟨i, rfl⟩
      simp only [y', dif_pos h]
      rw [hτinj h.choose_spec]
    rw [Pi.sub_apply, Real.norm_eq_abs, ← hy']
    exact (hbC (τ i)).trans (le_max_left _ _)
  · rintro _ ⟨b, hb, rfl⟩ z hz
    have hzb : z = fun w => Units.map w.1.embedding.toMonoidHom (xb b) := funext fun i => Units.ext (by
      rw [hz i, Units.coe_map, hτapp]
      simp only [hxbdef, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rw [← map_add, ← coe_algebraMap]
      rfl)
    rw [hzb]
    show χ (infIdele E (infUnit E _)) = _
    rw [infUnit_emb]
    exact key b hb
end GlobalTheory.HeckeInfTriv
