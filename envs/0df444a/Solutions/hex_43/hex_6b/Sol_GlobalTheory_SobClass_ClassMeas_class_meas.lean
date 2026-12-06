-- Prove2me | solution 1 for GlobalTheory.SobClass.ClassMeas.class_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:13.802374+00:00
-- url     : https://prove2.me/submissions/12ec624b-f4e0-4de9-b8da-08be70329944

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurablePeriodicArchRestriction
import Theorems.hex_04.hex_88.Thm_GlobalTheory_SobClass_ClassMeas_slice_le
import Theorems.hex_bd.hex_8d.Thm_GlobalTheory_SobClass_ClassMeas_continuous_toMixed
import Theorems.hex_b2.hex_a9.Thm_GlobalTheory_SobClass_ClassMeas_continuous_ofMixed
import Theorems.hex_1e.hex_9e.Thm_GlobalTheory_SobClass_ClassMeas_t2Space_adeleRing_of_numberField
import Theorems.hex_9c.hex_cc.Thm_GlobalTheory_SobClass_ClassMeas_isOpen_int
import Theorems.hex_3b.hex_2e.Thm_GlobalTheory_SobClass_ClassMeas_card_quot
import Theorems.hex_97.hex_e5.Thm_GlobalTheory_SobClass_ClassMeas_exists_rep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_69.hex_74.Thm_GlobalTheory_SobClass_archInc_add
import Theorems.hex_45.hex_b1.Thm_GlobalTheory_SobClass_evI_archInc
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_bb.hex_ba.Thm_GlobalTheory_SplitWeil_isOpen_int
import Theorems.hex_99.hex_f7.Thm_ReciprocityTheory_Aut_SplitPlace_card_quot
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass GlobalTheory.SobClass.ClassMeas
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.SobClass.ClassMeas
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∃ (μ : @Measure (κ → AF F) (borel _)), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ ∧ ∃ (a : ℕ) (C : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ f : (κ → AF F) → ENNReal, (∀ x a' : κ → AF F, (∀ i, evI F (a' i) = 0 ∧ ∀ v, evFin F v (a' i) ∈ v.adicCompletionIntegers F) → f (x + (m : AF F) • a') = f x) → ∀ x : κ → AF F, Measurable (fun y : κ → mixedEmbedding.mixedSpace F => f (x + GlobalTheory.SobClass.archInc F y)) → ∫⁻ y : κ → mixedEmbedding.mixedSpace F, f (x + GlobalTheory.SobClass.archInc F y) ≤ ENNReal.ofReal (C * (m : ℝ) ^ a) * ∫⁻ z, f z ∂μ := by
  intro F _ _ κ _
  letI : MeasurableSpace (κ → AF F) := borel _
  haveI : BorelSpace (κ → AF F) := ⟨rfl⟩
  haveI := t2Space_adeleRing_of_numberField F
  refine ⟨Measure.addHaar, inferInstance, ?_⟩
  let ι : (κ → mixedEmbedding.mixedSpace F) →+ (κ → AF F) := AddMonoidHom.mk' (archInc F) archInc_add
  let π : (κ → AF F) →+ (κ → mixedEmbedding.mixedSpace F) := AddMonoidHom.mk' (fun z i => evI F (z i))
    (fun z z' => funext fun i => map_add (InfiniteAdeleRing.ringEquiv_mixedSpace F) (z i).1 (z' i).1)
  have hι : Continuous ι := continuous_pi fun i =>
    Continuous.prodMk ((continuous_ofMixed F).comp (continuous_apply i)) continuous_const
  have hπ : Continuous π := continuous_pi fun i =>
    (continuous_toMixed F).comp (continuous_fst.comp (continuous_apply i))
  have hπι : ∀ y, π (ι y) = y := fun y => funext fun i => evI_archInc y i
  let I : Set (FiniteAdeleRing (𝓞 F) F) := {a | ∀ v, a v ∈ v.adicCompletionIntegers F}
  let K : Set (κ → AF F) := Set.pi Set.univ fun _ => (({0} : Set (Ainf F)) ×ˢ I : Set (Ainf F × Af F))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_singleton.prod (GlobalTheory.AdeleCocompact.isCompact_integral F)
  have h0 : {w | w - ι (π w) ∈ K} ∈ 𝓝 (0 : κ → AF F) := by
    have ho : IsOpen (Set.pi Set.univ fun _ : κ => {a : AF F | a.2 ∈ I}) :=
      isOpen_set_pi Set.finite_univ fun _ _ => (isOpen_int F).preimage continuous_snd
    refine mem_of_superset (ho.mem_nhds fun i _ v => zero_mem _) fun w hw i _ => ⟨?_, ?_⟩
    · show (w i).1 - (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
        (InfiniteAdeleRing.ringEquiv_mixedSpace F (w i).1) = 0
      rw [RingEquiv.symm_apply_apply, sub_self]
    · show (w i).2 - 0 ∈ I
      rw [sub_zero]
      exact hw i trivial
  haveI : BorelSpace (mixedEmbedding.mixedSpace F) := Prod.borelSpace
  haveI : MeasurableAdd (mixedEmbedding.mixedSpace F) := ContinuousAdd.measurableAdd
  haveI : (volume : Measure (κ → mixedEmbedding.mixedSpace F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨c, hc⟩ := slice_le (Measure.addHaar : Measure (κ → AF F)) volume ι π hι hπ hπι hK h0
  refine ⟨Module.finrank ℤ (𝓞 F) * Fintype.card κ, c, fun m hm f hf x hx => ?_⟩
  have hcard := card_quot F m
  haveI : Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  letI := Fintype.ofFinite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})
  have key := hc (κ → 𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})
    (fun q i => pairA F 0 (algebraMap (𝓞 F) (FiniteAdeleRing (𝓞 F) F) (q i).out)) ((fun a => (m : AF F) • a) '' K)
    (hK.image (continuous_const_smul _)) ?_ f ?_ x hx
  · rw [Fintype.card_fun, ← Nat.card_eq_fintype_card, hcard, ← pow_mul, ← mul_assoc] at key
    refine key.trans (le_of_eq ?_)
    congr 1
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← Nat.cast_pow, ENNReal.ofReal_natCast]
  · intro k hk
    choose q b hb e using fun i => exists_rep F m hm (k i).2 (hk i trivial).2
    refine ⟨q, fun i => pairA F 0 (b i), fun i _ => ⟨rfl, hb i⟩, funext fun i => Prod.ext ?_ (e i).symm⟩
    have : (k i).1 = 0 := (hk i trivial).1
    show ((m : AF F)).1 * 0 = (k i).1 - 0
    rw [this, mul_zero, sub_zero]
  · rintro z _ ⟨a, ha, rfl⟩
    refine hf z a fun i => ⟨?_, (ha i trivial).2⟩
    have : (a i).1 = 0 := (ha i trivial).1
    rw [evI, this, map_zero]
end GlobalTheory.SobClass.ClassMeas
