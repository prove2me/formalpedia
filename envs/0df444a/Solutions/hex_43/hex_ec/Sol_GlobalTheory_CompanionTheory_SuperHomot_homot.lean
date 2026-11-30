-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuperHomot.homot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:20:45.584125+00:00
-- url     : https://prove2.me/submissions/f1bec0a1-253d-4b0f-8af6-dbe34f36a442

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_fc.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeHomotopy
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CompanionTheory_SuperHomot_setIntegral_fderiv_eq_zero
import Theorems.hex_6b.hex_b4.Thm_GlobalTheory_CompanionTheory_SuperHomot_key_alg
import Theorems.hex_e9.hex_80.Thm_GlobalTheory_CompanionTheory_SuperHomot_trL_apply
import Theorems.hex_68.hex_c2.Thm_GlobalTheory_CompanionTheory_SuperHomot_trC_apply
import Theorems.hex_ca.hex_91.Thm_GlobalTheory_CompanionTheory_SuperHomot_trC_mul_comm
import Theorems.hex_3f.hex_1f.Thm_GlobalTheory_CompanionTheory_SuperHomot_hasDerivAt_A
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_CompanionTheory_SuperHomot_fderiv_b
import Theorems.hex_e5.hex_ba.Thm_GlobalTheory_CompanionTheory_SuperHomot_contDiffOn_b
import Theorems.hex_4c.hex_39.Thm_GlobalTheory_CompanionTheory_SuperHomot_clm_fst_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Set
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuperHomot
variable {I : Type} [Fintype I] [DecidableEq I]
namespace GlobalTheory.CompanionTheory.SuperHomot
theorem _root_.solution : PositivityTheory.RgBcC.Homot := by
  intro I _ _ V _ _ _ e c S Γ U o K hU hconv ho hec hΓe hΓc hΓS hS hSe hSd hK hΓK hch hex
  obtain ⟨C, hCU, hC, hsupp⟩ := hex
  have hUU : IsOpen (U ×ˢ U) := hU.prod hU
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ U, path o s v ∈ U ×ˢ U := fun s hs v hv =>
    ⟨hconv hv ho hs.1 (by linarith [hs.2]) (by ring), hv⟩
  have hKd : ∀ y ∈ U ×ˢ U, DifferentiableAt ℝ K y := fun y hy =>
    (hK.contDiffAt (hUU.mem_nhds hy)).differentiableAt (by simp)
  have hSdiff : Differentiable ℝ S := hS.differentiable (by simp)
  have hSc : Continuous S := hS.continuous
  have hdS : Continuous (deriv S) := hS.continuous_deriv (by simp)
  have hPc : Continuous (fun p : ℝ × (I → ℝ) => path o p.1 p.2) := by
    unfold path; fun_prop
  have hPv : ∀ s, Continuous (path o s : (I → ℝ) → _) := fun s => by
    unfold path; fun_prop
  set D : ℝ → (I → ℝ) → ℂ := fun s v => trL (Γ * deriv S s * K (path o s v)) +
    trL (Γ * S s * fderiv ℝ K (path o s v) (v - o, 0)) with hD
  set A : ℝ → (I → ℝ) → ℂ := fun s v => trL (Γ * S s * K (path o s v)) with hA
  have hDc : ContinuousOn (Function.uncurry D) (Icc 0 1 ×ˢ U) := by
    have hmaps : MapsTo (fun p : ℝ × (I → ℝ) => path o p.1 p.2) (Icc 0 1 ×ˢ U) (U ×ˢ U) :=
      fun p hp => hpath _ hp.1 _ hp.2
    have hKc := hK.continuousOn.comp hPc.continuousOn hmaps
    have hFc := (hK.continuousOn_fderiv_of_isOpen hUU (by simp)).comp hPc.continuousOn hmaps
    have h1 : ContinuousOn (fun p : ℝ × (I → ℝ) => Γ * deriv S p.1) (Icc 0 1 ×ˢ U) :=
      Continuous.continuousOn (by fun_prop)
    have h2 : ContinuousOn (fun p : ℝ × (I → ℝ) => Γ * S p.1) (Icc 0 1 ×ˢ U) :=
      Continuous.continuousOn (by fun_prop)
    have h3 : ContinuousOn (fun p : ℝ × (I → ℝ) => ((p.2 - o, 0) : (I → ℝ) × (I → ℝ))) (Icc 0 1 ×ˢ U) :=
      Continuous.continuousOn (by fun_prop)
    exact (trL.continuous.comp_continuousOn (h1.mul hKc)).add
      (trL.continuous.comp_continuousOn (h2.mul (hFc.clm_apply h3)))
  have hFTC : ∀ v ∈ U, ∫ s in (0 : ℝ)..1, D s v = A 1 v - A 0 v := by
    intro v hv
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => A s v) (f' := fun s => D s v)
      (fun s hs => ?_) ?_
    · rw [uIcc_of_le zero_le_one] at hs
      exact hasDerivAt_A K S Γ o v s (hSdiff s) (hKd _ (hpath s hs v hv))
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      exact hDc.comp (f := fun s : ℝ => (s, v)) (Continuous.continuousOn (by fun_prop))
        (fun s hs => ⟨hs, hv⟩)
  have hcomm : ∀ y ∈ U ×ˢ U, ∀ w, Γ * fderiv ℝ K y w = fderiv ℝ K y w * Γ := by
    intro y hy w
    have h1 := (hKd y hy).hasFDerivAt.const_mul Γ
    have h2 := (hKd y hy).hasFDerivAt.mul_const' Γ
    have h3 : (fun y => Γ * K y) = fun y => K y * Γ := funext hΓK
    rw [h3] at h1
    have h4 := congrArg (fun L => L w) (h1.unique h2)
    simpa using h4
  have hdiv : ∀ s ∈ Icc (0 : ℝ) 1, ∫ v in C, D s v = 0 := by
    intro s hs
    set b : I → (I → ℝ) → ℂ := fun i v => trL (Γ * e i * S s * (∑ j, (v - o) j • c j) * K (path o s v)) with hb
    have hbd : ∀ i, ContDiffOn ℝ 1 (b i) U := fun i =>
      contDiffOn_b K (Γ * e i * S s) c o s hK (hpath s hs)
    have hz : ∀ i, ∀ v ∈ U, v ∉ C → ∀ᶠ w in nhds v, b i w = 0 := by
      intro i v hv hvC
      have h : ∀ᶠ y in nhds (path o s v), K y = 0 := hsupp s hs v hv hvC
      filter_upwards [((hPv s).tendsto v).eventually h] with w hw
      simp [hb, hw]
    have hpt : ∀ v ∈ U, D s v = ∑ i, fderiv ℝ (b i) v (Pi.single i 1) := by
      intro v hv
      have hy := hpath s hs v hv
      set y := path o s v with hydef
      have hk := key_alg (trC (V := V)) trC_mul_comm e c (fun i => fderiv ℝ K y (Pi.single i 1, 0))
        (fun i => fderiv ℝ K y (0, Pi.single i 1)) Γ (S s) (K y) (s : ℂ) (fun j => (((v - o) j : ℝ) : ℂ))
        hec hΓc (hΓS s) (fun i => hSe s i) (fun i => hcomm y hy _) (hch y hy)
      simp only [Complex.coe_smul, trC_apply] at hk
      have hfd : ∀ i, fderiv ℝ (b i) v (Pi.single i 1) =
          trL (Γ * e i * S s * c i * K y) +
            trL (Γ * e i * S s * (∑ j, (v - o) j • c j) *
              (s • fderiv ℝ K y (Pi.single i 1, 0) + fderiv ℝ K y (0, Pi.single i 1))) := by
        intro i
        have h := fderiv_b K (Γ * e i * S s) c o v (Pi.single i 1) s (hKd _ hy)
        have h1 : (∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j • c j) = c i := by
          simp [Pi.single_apply]
        have h2 : fderiv ℝ K y (s • (Pi.single i 1 : I → ℝ), (Pi.single i 1 : I → ℝ)) =
            s • fderiv ℝ K y (Pi.single i 1, 0) + fderiv ℝ K y (0, Pi.single i 1) := by
          rw [← map_smul, ← map_add]
          simp
        rw [h1, ← hydef, h2] at h
        exact h
      simp only [hfd]
      rw [← hk, hD]
      simp only
      rw [hSd s, ← hydef, clm_fst_eq]
    have hcalc : ∫ v in C, D s v = ∑ i, ∫ v in C, fderiv ℝ (b i) v (Pi.single i 1) := by
      rw [setIntegral_congr_fun hC.measurableSet (fun v hv => hpt v (hCU hv))]
      refine integral_finset_sum _ fun i _ => ?_
      exact ((((hbd i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hCU).integrableOn_compact hC
    rw [hcalc]
    exact Finset.sum_eq_zero fun i _ => setIntegral_fderiv_eq_zero hU hCU hC (b i) (hbd i) (hz i) _
  have hAc : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (A s) U := fun s hs =>
    trL.continuous.comp_continuousOn (continuousOn_const.mul
      (hK.continuousOn.comp (hPv s).continuousOn (hpath s hs)))
  have hint : Integrable (Function.uncurry D) ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict C)) := by
    rw [Measure.prod_restrict, uIoc_of_le zero_le_one]
    have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ C) := isCompact_Icc.prod hC
    have h : IntegrableOn (Function.uncurry D) (Icc (0 : ℝ) 1 ×ˢ C) (volume.prod volume) :=
      (hDc.mono (prod_mono_right hCU)).integrableOn_compact hc
    exact h.mono_set (prod_mono_left Ioc_subset_Icc_self)
  have hz1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ U \ C, A s v = 0 := by
    intro s hs v hv
    have h : K (path o s v) = 0 := (hsupp s hs v hv.1 hv.2).self_of_nhds
    simp [hA, h]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hgoal : ∫ v in U, A 1 v = ∫ v in U, A 0 v := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hCU (hz1 1 h1),
      setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hCU (hz1 0 h0),
      ← sub_eq_zero, ← integral_sub (((hAc 1 h1).mono hCU).integrableOn_compact hC)
        (((hAc 0 h0).mono hCU).integrableOn_compact hC)]
    calc ∫ v in C, (A 1 v - A 0 v) = ∫ v in C, ∫ s in (0 : ℝ)..1, D s v :=
          setIntegral_congr_fun hC.measurableSet (fun v hv => (hFTC v (hCU hv)).symm)
      _ = ∫ s in (0 : ℝ)..1, ∫ v in C, D s v := (intervalIntegral_integral_swap hint).symm
      _ = ∫ s in (0 : ℝ)..1, (0 : ℂ) := intervalIntegral.integral_congr fun s hs =>
          hdiv s (by rwa [uIcc_of_le zero_le_one] at hs)
      _ = 0 := by simp
  have hp1 : ∀ v, path o 1 v = (v, v) := fun v => by simp [path]
  have hp0 : ∀ v, path o 0 v = (o, v) := fun v => by simp [path]
  simp only [hA, hp1, hp0, trL_apply] at hgoal
  exact hgoal
end GlobalTheory.CompanionTheory.SuperHomot
