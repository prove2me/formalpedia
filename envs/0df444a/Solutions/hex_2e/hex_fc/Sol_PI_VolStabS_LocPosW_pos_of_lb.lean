-- Prove2me | solution 1 for PI.VolStabS.LocPosW.pos_of_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:35:24.257738+00:00
-- url     : https://prove2.me/submissions/c04af7a9-201c-4c54-81c1-a8dbf07df371

import Mathlib
import Definitions.hex_e4.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSt
import Definitions.hex_2b.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FreeOpen
import Definitions.hex_d6.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibInf
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set
open scoped TensorProduct ENNReal
open PI.VolStabS.LocPosW
namespace PI.VolStabS.LocPosW
theorem _root_.solution {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure V} {ν : Measure X} {f : V → Y} {ι : X → Y} (hι : Function.Injective ι)
    {U : Set V} {fib : X → Measure V} (hfib : IsFibreFamily μ f ι U ν Set.univ fib)
    {f' : V → X} (hf' : Continuous f') (hff : ∀ v, f v = ι (f' v))
    {φ : V → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hφ0 : ∀ v, 0 ≤ φ v) {W : Set V} (hWU : W ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hWφ : ∀ v ∈ W, δ ≤ φ v) {b0 : X} {c : ℝ≥0∞} (hc : 0 < c) (hc' : c ≠ ⊤) {N : Set X}
    (hN : N ∈ 𝓝 b0) (hlb : ∀ S ⊆ N, MeasurableSet S → c * ν S ≤ μ (f ⁻¹' (ι '' S) ∩ W))
    (hνpos : ∀ O : Set X, IsOpen O → O.Nonempty → ν O ≠ 0) (hνfin : ∃ N' ∈ 𝓝 b0, ν N' < ⊤) :
    0 < ∫ v, φ v ∂(fib b0) := by
  classical
  set g : X → ℝ := fun b => ∫ v, φ v ∂(fib b) with hg
  obtain ⟨hint, hcont⟩ := hfib.2.2 φ hφc hφs hφU
  have hgc : ContinuousAt g b0 := (hcont b0 (mem_univ _)).continuousAt univ_mem
  by_contra hneg
  push Not at hneg
  set η := δ * c.toReal with hηdef
  have hη : 0 < η := mul_pos hδ (ENNReal.toReal_pos hc.ne' hc')
  obtain ⟨N', hN', hN'fin⟩ := hνfin
  have hev : ∀ᶠ b in 𝓝 b0, g b < η := hgc.eventually (Iio_mem_nhds (lt_of_le_of_lt hneg hη))
  obtain ⟨O, hOsub, hOo, hbO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hN hN') hev)
  have hOm : MeasurableSet O := hOo.measurableSet
  have hOpos : ν O ≠ 0 := hνpos O hOo ⟨b0, hbO⟩
  have hOfin : ν O ≠ ⊤ := ne_top_of_le_ne_top hN'fin.ne (measure_mono fun b hb => (hOsub hb).1.2)
  have hfO : f ⁻¹' (ι '' O) = f' ⁻¹' O := by
    ext v
    simp only [mem_preimage, mem_image, hff, hι.eq_iff, exists_eq_right]
  let ψ : V → ℝ≥0∞ := (f ⁻¹' (ι '' O)).indicator (fun v => ENNReal.ofReal (φ v))
  have hψm : Measurable ψ := by
    refine Measurable.indicator (ENNReal.measurable_ofReal.comp hφc.measurable) ?_
    rw [hfO]
    exact hf'.measurable hOm
  have hdis := hfib.2.1 ψ hψm
  have hin : ∀ b, ∫⁻ v, ψ v ∂(fib b) = O.indicator (fun b => ENNReal.ofReal (g b)) b := by
    intro b
    have hnull := hfib.1 b
    by_cases hb : b ∈ O
    · rw [indicator_of_mem hb]
      have hae : ψ =ᵐ[fib b] fun v => ENNReal.ofReal (φ v) := by
        refine ae_iff.2 (measure_mono_null (fun v hv => ?_) hnull)
        intro hvin
        apply hv
        have h1 : f v = ι b := hvin.1
        have h2 : f' v = b := hι (by rw [← hff]; exact h1)
        have h3 : v ∈ f ⁻¹' (ι '' O) := by rw [hfO]; show f' v ∈ O; rw [h2]; exact hb
        exact indicator_of_mem h3 _
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal (hint b (mem_univ b)) (ae_of_all _ hφ0)]
    · rw [indicator_of_notMem hb]
      have hae : ψ =ᵐ[fib b] 0 := by
        refine ae_iff.2 (measure_mono_null (fun v hv => ?_) hnull)
        intro hvin
        apply hv
        have h1 : f v = ι b := hvin.1
        have h2 : f' v = b := hι (by rw [← hff]; exact h1)
        have h3 : v ∉ f ⁻¹' (ι '' O) := by rw [hfO]; show f' v ∉ O; rw [h2]; exact hb
        exact indicator_of_notMem h3 _
      rw [lintegral_congr_ae hae]
      simp
  simp_rw [hin] at hdis
  rw [lintegral_indicator hOm] at hdis
  have hup : ∫⁻ b in O, ENNReal.ofReal (g b) ∂ν < ∫⁻ b in O, ENNReal.ofReal η ∂ν := by
    have hle : ∫⁻ b in O, ENNReal.ofReal (g b) ∂ν ≤ ∫⁻ b in O, ENNReal.ofReal η ∂ν :=
      setLIntegral_mono measurable_const fun b hb => ENNReal.ofReal_le_ofReal (hOsub hb).2.le
    refine setLIntegral_strict_mono hOm hOpos measurable_const ?_ (ae_of_all _ fun b hb => ?_)
    · refine ne_top_of_le_ne_top ?_ hle
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hOfin
    · exact (ENNReal.ofReal_lt_ofReal_iff hη).2 (hOsub hb).2
  rw [setLIntegral_const] at hup
  have hlow : ENNReal.ofReal η * ν O ≤ ∫⁻ v in U, ψ v ∂μ := by
    calc ENNReal.ofReal η * ν O = ENNReal.ofReal δ * (c * ν O) := by
          rw [hηdef, ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_toReal hc', mul_assoc]
      _ ≤ ENNReal.ofReal δ * μ (f ⁻¹' (ι '' O) ∩ W) :=
          mul_le_mul_right (hlb O (fun b hb => (hOsub hb).1.1) hOm) _
      _ = ∫⁻ v in f ⁻¹' (ι '' O) ∩ W, ENNReal.ofReal δ ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ v in f ⁻¹' (ι '' O) ∩ W, ψ v ∂μ :=
          setLIntegral_mono hψm fun v hv => by
            show ENNReal.ofReal δ ≤ (f ⁻¹' (ι '' O)).indicator (fun v => ENNReal.ofReal (φ v)) v
            rw [indicator_of_mem hv.1]
            exact ENNReal.ofReal_le_ofReal (hWφ v hv.2)
      _ ≤ ∫⁻ v in U, ψ v ∂μ := lintegral_mono_set (inter_subset_right.trans hWU)
  rw [hdis] at hlow
  exact lt_irrefl _ (hlow.trans_lt hup)
end PI.VolStabS.LocPosW
