-- Prove2me | solution 1 for GlobalTheory.Jet.form_eq_zero_of_casK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:50.365747+00:00
-- url     : https://prove2.me/submissions/9e30ed38-f14a-4734-ba02-ec7bdd6af88f

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KHighestEqSmulOfMinusKilled
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4e.hex_1c.Thm_Formalism_REAL_admissibleArrays_apply_mem
import Theorems.hex_60.hex_77.Thm_Formalism_REAL_admissibleArrays_invariant
import Theorems.hex_d5.hex_06.Thm_Formalism_REAL_compactCasimir_apply
import Theorems.hex_d9.hex_71.Thm_Formalism_REAL_indexArray_ext
import Theorems.hex_84.hex_1d.Thm_Formalism_REAL_inner_eq_sum_firstPositionSlice
import Theorems.hex_45.hex_eb.Thm_Formalism_REAL_inner_permutePositions
import Theorems.hex_ef.hex_c7.Thm_Formalism_REAL_isotypicPart_le
import Theorems.hex_fa.hex_f9.Thm_Formalism_REAL_mem_symmetricArrays
import Theorems.hex_a8.hex_bc.Thm_Formalism_REAL_nPos
import Theorems.hex_1f.hex_59.Thm_Formalism_REAL_permutePositions_apply
import Theorems.hex_b0.hex_34.Thm_Formalism_REAL_re_inner_self_indexArray
import Theorems.hex_2e.hex_54.Thm_Formalism_REAL_typesSplit
import Theorems.hex_31.hex_37.Thm_GlobalTheory_Jet_permute_mem_highest_jets
import Theorems.hex_c0.hex_c2.Thm_GlobalTheory_Jet_sliceIns_mem
import Theorems.hex_92.hex_d3.Thm_GlobalTheory_Jet_slice_eq_zero_of_compact
import Theorems.hex_32.hex_fb.Thm_GlobalTheory_Jet_slice_mem_highest_jets
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_Jet_slice_sliceIns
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet
namespace GlobalTheory.Jet
theorem _root_.solution (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g : ℝ) (u : V) (j : ℕ) (hE : GlRel E)
    (hU : IsUnitary ε E) (hu : KHighest ε E (LamOf ε lam) u) (hfd : FiniteDimensional ℂ (kSpan ε E u))
    (hgap : ∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b) (hg : 2 * (n : ℝ) < g)
    (T : Arr V n (j + 1) →ₗ[ℂ] ℂ)
    (hTc : ∀ F ∈ arrV0 ε E u (j + 1),
      T (CasK ε (arrE E (j + 1)) F - ((ckv ε (LamOf ε lam) : ℝ) : ℂ) • F) = 0)
    (hTs : ∀ F ∈ arrV0 ε E u (j + 1), ∀ s : Equiv.Perm (Fin (j + 1)), T (permArr V n s F) = T F)
    (hTm : ∀ F ∈ arrV0 ε E u (j + 1), (∀ α', sliceLin V n α' F ∈ Vminus ε E (LamOf ε lam) u) → T F = 0) :
    ∀ F ∈ arrV0 ε E u (j + 1), T F = 0 := by
  haveI : FiniteDimensional ℂ (kSpan ε E u) := hfd
  haveI hWfd : FiniteDimensional ℂ (arrV0 ε E u (j + 1)) := by
    let φ : arrV0 ε E u (j + 1) →ₗ[ℂ] ((Fin (j + 1) → Fin n × Fin n) → kSpan ε E u) :=
      LinearMap.pi fun α => LinearMap.codRestrict (kSpan ε E u)
        ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin (j + 1) → Fin n × Fin n => V) α ∘ₗ
          arrOf V n (j + 1)) ∘ₗ (arrV0 ε E u (j + 1)).subtype)
        (fun F => admissibleArrays_apply_mem F.2 α)
    refine Module.Finite.of_injective φ ?_
    intro F G h
    apply Subtype.ext
    apply indexArray_ext
    intro α
    have h' := congrArg (fun f => ((f α : kSpan ε E u) : V)) h
    simpa [φ, arrOf] using h'
  haveI : CompleteSpace (arrV0 ε E u (j + 1)) := FiniteDimensional.complete ℂ _
  let f : arrV0 ε E u (j + 1) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (T ∘ₗ (arrV0 ε E u (j + 1)).subtype)
  let G0 : arrV0 ε E u (j + 1) := (InnerProductSpace.toDual ℂ (arrV0 ε E u (j + 1))).symm f
  have hGW : (G0 : Arr V n (j + 1)) ∈ arrV0 ε E u (j + 1) := G0.2
  have hG : ∀ F ∈ arrV0 ε E u (j + 1), T F = ⟪(G0 : Arr V n (j + 1)), F⟫_ℂ := by
    intro F hF
    have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := arrV0 ε E u (j + 1)) (x := ⟨F, hF⟩) (y := f)
    rw [Submodule.coe_inner] at h1
    rw [h1]
    rfl
  set G : Arr V n (j + 1) := (G0 : Arr V n (j + 1)) with hGdef

  have hinv : ∀ (s : Equiv.Perm (Fin (j + 1))) (H : Arr V n (j + 1)),
      permArr V n s (permArr V n s⁻¹ H) = H := by
    intro s H
    apply indexArray_ext
    intro α
    simp [permutePositions_apply]
  have hsym : G ∈ symSub V n (j + 1) := by
    rw [mem_symmetricArrays]
    intro s
    have hD : permArr V n s G - G ∈ arrV0 ε E u (j + 1) :=
      Submodule.sub_mem _ (permute_mem_highest_jets hGW s) hGW
    have horth : ∀ F ∈ arrV0 ε E u (j + 1), ⟪permArr V n s G - G, F⟫_ℂ = 0 := by
      intro F hF
      rw [inner_sub_left, sub_eq_zero]
      calc ⟪permArr V n s G, F⟫_ℂ = ⟪permArr V n s G, permArr V n s (permArr V n s⁻¹ F)⟫_ℂ := by
            rw [hinv]
        _ = ⟪G, permArr V n s⁻¹ F⟫_ℂ := inner_permutePositions s _ _
        _ = T (permArr V n s⁻¹ F) := (hG _ (permute_mem_highest_jets hF _)).symm
        _ = T F := hTs F hF s⁻¹
        _ = ⟪G, F⟫_ℂ := hG F hF
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hD))

  obtain ⟨hpm, hsup⟩ := typesSplit V n ε E (LamOf ε lam) u hE hU hu hfd
  have hVm : Vminus ε E (LamOf ε lam) u ≤ arrV0 ε E u 1 :=
    isotypicPart_le ε (arrE E 1) _ _ (admissibleArrays_invariant ε E u 1)
  have hslice : ∀ α', sliceLin V n α' G ∈ Vplus ε E (LamOf ε lam) u := by
    intro α'
    by_cases hα : ∀ i, ε (α' i).1 ≠ ε (α' i).2
    · have hP : sliceLin V n α' G ∈ arrV0 ε E u 1 := slice_mem_highest_jets hGW α'
      have hperp : ∀ m ∈ Vminus ε E (LamOf ε lam) u, ⟪sliceLin V n α' G, m⟫_ℂ = 0 := by
        intro m hm
        have hins : sliceIns α' m ∈ arrV0 ε E u (j + 1) := sliceIns_mem hα (hVm hm)
        have hT0 : T (sliceIns α' m) = 0 := by
          apply hTm _ hins
          intro β'
          rw [slice_sliceIns]
          split_ifs
          · exact hm
          · exact zero_mem _
        rw [hG _ hins, inner_eq_sum_firstPositionSlice] at hT0
        have hterm : ∀ β' : Fin j → Fin n × Fin n,
            ⟪sliceLin V n β' G, sliceLin V n β' (sliceIns α' m)⟫_ℂ =
              if β' = α' then ⟪sliceLin V n α' G, m⟫_ℂ else 0 := by
          intro β'
          rw [slice_sliceIns]
          split_ifs with h
          · rw [h]
          · exact inner_zero_right _
        simpa only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hT0
      rw [← hsup] at hP
      obtain ⟨p, hp, m, hm, hpmE⟩ := Submodule.mem_sup.mp hP
      have hmm : ⟪m, m⟫_ℂ = 0 := by
        have h1 := hperp m hm
        rw [← hpmE, inner_add_left, hpm p hp m hm, zero_add] at h1
        exact h1
      rw [inner_self_eq_zero] at hmm
      rw [← hpmE, hmm, add_zero]
      exact hp
    · rw [slice_eq_zero_of_compact hGW α' hα]
      exact zero_mem _
  have hN : G ∈ Nset ε E (LamOf ε lam) u j := by
    simp only [Formalism.REAL.Nset, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]
    exact ⟨⟨hGW, hsym⟩, hslice⟩

  have hCW : CasK ε (arrE E (j + 1)) G ∈ arrV0 ε E u (j + 1) := by
    rw [compactCasimir_apply]
    refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
    split_ifs with h
    · exact admissibleArrays_invariant ε E u (j + 1) a b h _ (admissibleArrays_invariant ε E u (j + 1) b a h.symm G hGW)
    · exact zero_mem _
  have hc := hTc G hGW
  rw [hG _ (Submodule.sub_mem _ hCW (Submodule.smul_mem _ _ hGW)), inner_sub_right,
    inner_smul_right, sub_eq_zero] at hc
  have hre : (⟪G, CasK ε (arrE E (j + 1)) G⟫_ℂ).re = ckv ε (LamOf ε lam) * ‖G‖ ^ 2 := by
    rw [hc, Complex.re_ofReal_mul, re_inner_self_indexArray]
  have hpos := nPos V n ε E lam g u j hE hU hu hfd hgap G hN
  rw [hre] at hpos
  have hgn : 0 < g - 2 * (n : ℝ) := by linarith
  have hk : 0 < 2 * ((j : ℝ) + 1) * (g - 2 * (n : ℝ)) := by positivity
  have hsq : ‖G‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G‖]
  have hG0 : G = 0 := by
    have : ‖G‖ = 0 := by nlinarith [norm_nonneg G]
    exact norm_eq_zero.mp this
  intro F hF
  rw [hG F hF, hG0, inner_zero_left]
end GlobalTheory.Jet
