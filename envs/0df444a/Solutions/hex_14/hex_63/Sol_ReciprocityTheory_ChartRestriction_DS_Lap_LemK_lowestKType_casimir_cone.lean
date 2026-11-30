-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lowestKType_casimir_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:48:02.565145+00:00
-- url     : https://prove2.me/submissions/e76f0a52-c28e-4d2d-9315-053eddd52431

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
import Definitions.hex_bc.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_DatumLinkStd
import Definitions.hex_89.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_24.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_s__sC_28cb1255ff7f
import Theorems.hex_eb.hex_9b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__sA_56aee1ca0e0e
import Theorems.hex_0b.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_47.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_exists_stable
import Theorems.hex_31.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_isKRelation_compactWordAction
import Theorems.hex_95.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_lift0
import Theorems.hex_38.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_tensV_eq
import Theorems.hex_6c.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_verma_weight
import Theorems.hex_a4.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_datum_link_std
import Theorems.hex_c2.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_exists_isMu
import Theorems.hex_34.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vM
import Theorems.hex_35.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_trace_integral
import Theorems.hex_73.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_vector_exists
import Theorems.hex_96.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_root_swap_eq_neg
import Theorems.hex_9d.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_weight_sub_mem_rootCone
import Theorems.hex_0b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_wordSpan_isKStable
import Theorems.hex_69.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_word_isWeightVector
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_9e.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_kirrWord_mem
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
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : ∀ (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (V : Submodule ℂ D),
    IsURepOn (UJset ε) σ → IsDerivedOn ε σ D E → IsKIrrHW ε E (lowK ε lam) V →
      (∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v) →
      (∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) →
      (∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) → StrictAnti lam →
      GapAtLeast ε lam h →
      max ((n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1)
        (16 * (n : ℝ) * (min (pOf ε) (qOf ε) : ℝ) + 8 * Real.sqrt (2 * (min (pOf ε) (qOf ε) : ℝ))) < h →
      1 ≤ pOf ε → 1 ≤ qOf ε →
      ∀ (μ : Fin n → ℝ) (w : D), w ∈ genSub E V → w ≠ 0 → IsKHWVec ε E μ w →
        InRootCone (μ - lowK ε lam) := by
  intro ε lam h H _ _ _ σ D E V hσ hD hV hc hVK hint hanti hgap hbig hp hq ν w hw hw0 hk
  have hlam : S7.IsHCParam lam := ⟨hanti, hint⟩
  have hstd : StdGap ε lam := ⟨hanti, h, hgap, lt_of_le_of_lt (le_max_left _ _) hbig⟩
  have h8 : 8 * (n : ℝ) * S7.q0 ε < h := by
    have h1 := lt_of_le_of_lt (le_max_right _ _) hbig
    have e : (min (pOf ε) (qOf ε) : ℝ) = (S7.q0 ε : ℝ) := by simp [S7.q0, Nat.cast_min]
    rw [e] at h1
    have : 0 ≤ (n : ℝ) * S7.q0 ε := by positivity
    nlinarith [Real.sqrt_nonneg (2 * (S7.q0 ε : ℝ))]
  obtain ⟨T⟩ := HW.kType_exists ε lam hlam
  obtain ⟨μ, hμ⟩ := exists_isMu hlam
  obtain ⟨ι, hcoef, -, hιK⟩ := datum_link_std hσ hD hV hc hVK hlam hgap hstd h8 (le_min hp hq) T hμ
  obtain ⟨hEM, hlow, hwt, hgen⟩ := k2vM lam μ hμ
  have hVst := hV.2.1
  have : FiniteDimensional ℂ V := hV.1
  have hw1 := lowestKType_vector_exists ε lam σ D E V hσ hD hV T ι hιK
  have hU := isKUnitary_of_isInfUnitary (isInfUnitary_of_isDerivedOn hσ hD)
  have hℓ : ∀ (a : Fin n) (v w : V), (w : D) = E a a v →
      submoduleEvaluationFunctional V (ι.symm T.w) w = ((lowK ε lam a : ℝ) : ℂ) * submoduleEvaluationFunctional V (ι.symm T.w) v := by
    intro a v w hw
    have e1 : submoduleEvaluationFunctional V (ι.symm T.w) w = inner ℂ ((ι.symm T.w : V) : D) (w : D) := rfl
    have e2 : submoduleEvaluationFunctional V (ι.symm T.w) v = inner ℂ ((ι.symm T.w : V) : D) (v : D) := rfl
    rw [e1, e2, hw, ← hU a a rfl, hw1.1 a, inner_smul_left, Complex.conj_ofReal]
  obtain ⟨u, hu, hTu⟩ := Cone.lift0 hVst hD.glRep hU (f := fun _ => w) (fun _ => hw) (fun _ => hk)
  have hA := Cone.isKRelation_compactWordAction hVst hD.glRep
  set θ := sθ V (eMM μ) (phiMM μ) (submoduleEvaluationFunctional V (ι.symm T.w)) with hθ
  have hex : ∃ l, KirrLow ε l ∧ θ (kirrWord (Cone.compactWordAction ε E V hVst) u l) ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨W, h1, h2, h3⟩ := Cone.exists_stable hVst (eMM μ) (phiMM μ) (submoduleEvaluationFunctional V (ι.symm T.w)) _
      (wordSpan_isKStable hA hu) (fun x hx =>
        (Submodule.span_le (p := LinearMap.ker θ)).mpr (by rintro _ ⟨l, hl, rfl⟩; exact hno l hl) hx)
    have h4 := lowestKType_trace_integral ε lam H σ D E V hσ hD hV hint hanti T μ ι hμ hcoef W h2 h3 u
      (h1 (kirrWord_mem (l := []) u (by simp [KirrLow])))
    rw [hTu] at h4
    have hn : 0 < n := lt_of_lt_of_le hp (by
      simpa [pOf] using Finset.card_filter_le (univ : Finset (Fin n)) fun a => ε a = true)
    exact hw0 (congrFun h4 ⟨0, hn⟩)
  obtain ⟨l, hl, hx⟩ := hex
  set x := kirrWord (Cone.compactWordAction ε E V hVst) u l with hxd
  obtain ⟨c, hc0⟩ := Function.ne_iff.mp hx
  have hwt2 : ∀ a, eMM μ a a (θ x c) =
      (((kirrWt ν l - lowK ε lam + (lam + rho n)) a : ℝ) : ℂ) • θ x c := by
    intro a
    have h1 := congrFun (sθ_sA ε E V hVst (eMM μ) hEM (phiMM μ) (lam + rho n) (lowK ε lam) hwt
      (submoduleEvaluationFunctional V (ι.symm T.w)) hℓ a x) c
    have h2 := congrFun (congrArg θ (word_isWeightVector hA hu.1 l hl a)) c
    rw [← hxd, Cone.compactWordAction, LinearMap.sub_apply, map_sub, map_smul, Pi.sub_apply, h1, Cone.sθ_sC,
      Pi.add_apply, Cone.tensV_eq] at h2
    simp only [Pi.smul_apply, ← hθ] at h2
    have h3 : eMM μ a a (θ x c) = (kirrWt ν l a : ℂ) • θ x c -
        ((lowK ε lam a - (lam + rho n) a : ℝ) : ℂ) • θ x c := by rw [← h2]; abel
    rw [h3, ← sub_smul]
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
  have h5 := Cone.verma_weight (eMM μ) hEM (phiMM μ) (lam + rho n) hlow hwt hgen hc0 hwt2
  have h6 := root_swap_eq_neg (weight_sub_mem_rootCone ν l hl) h5
  convert h6 using 1
  abel
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
