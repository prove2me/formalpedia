-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobCube.sobolev_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:30:43.396758+00:00
-- url     : https://prove2.me/submissions/2fca8061-aea6-4fd5-9067-b47d74cfbe83

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
import Theorems.hex_1a.hex_f2.Thm_GlobalTheory_CompanionTheory_SobCube_marg_bound
import Theorems.hex_a9.hex_63.Thm_GlobalTheory_CompanionTheory_SobCube_contDiffOn_pd
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_CompanionTheory_SobCube_update_mem_cube
import Theorems.hex_81.hex_71.Thm_GlobalTheory_CompanionTheory_SobCube_line_bound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_b9.Thm_GlobalTheory_CompanionTheory_SobGL_pd_nil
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
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube
namespace GlobalTheory.CompanionTheory.SobCube
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ε : ℝ), 0 < ε →
    ∃ (T : Finset (List ι)) (C : ℝ), 0 ≤ C ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (U : Set (ι → ℝ)) (F : (ι → ℝ) → V), IsOpen U → Set.Icc (0 : ι → ℝ) (fun _ => ε) ⊆ U → ContDiffOn ℝ ∞ F U →
        ‖F 0‖ ^ 2 ≤ C * ∑ L ∈ T, ∫ t in Set.Icc (0 : ι → ℝ) (fun _ => ε), ‖pd L F t‖ ^ 2 := by
  intro ι _ _ ε hε
  have hc0 : 0 ≤ 2 / ε + 2 * ε := by positivity
  refine ⟨Tl (Finset.univ : Finset ι).toList,
    (2 * (2 / ε + 2 * ε)) ^ (Finset.univ : Finset ι).toList.length, by positivity, ?_⟩
  intro V _ _ _ U F hU hKU hF
  set c0 : ℝ := 2 / ε + 2 * ε with hc0def
  set K : Set (ι → ℝ) := Set.Icc (0 : ι → ℝ) (fun _ => ε) with hKdef
  have hKm : MeasurableSet K := measurableSet_Icc
  have hKc : IsCompact K := isCompact_Icc
  have hcont : ∀ L, ContinuousOn (pd L F) K := fun L =>
    (contDiffOn_pd hU hF L).continuousOn.mono hKU
  set Gf : List ι → (ι → ℝ) → ℝ≥0∞ :=
    fun L => K.indicator (fun t => ENNReal.ofReal (‖pd L F t‖ ^ 2)) with hGf
  have hm : ∀ L, Measurable (Gf L) := by
    intro L
    classical
    have h1 : ContinuousOn (fun t => ENNReal.ofReal (‖pd L F t‖ ^ 2)) K :=
      ENNReal.continuous_ofReal.comp_continuousOn ((hcont L).norm.pow 2)
    have h2 := h1.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞))) hKm
    have h3 : (fun _ : ι → ℝ => (0 : ℝ≥0∞)) = 0 := rfl
    rw [h3, Set.piecewise_eq_indicator] at h2
    exact h2
  have H : ∀ (L : List ι) (i : ι) (x : ι → ℝ), x ∈ K → x i = 0 →
      Gf L x ≤ ENNReal.ofReal c0 * (∫⁻ s in Set.Icc (0 : ℝ) ε, Gf L (Function.update x i s))
        + ENNReal.ofReal c0 * ∫⁻ s in Set.Icc (0 : ℝ) ε, Gf (i :: L) (Function.update x i s) := by
    intro L i x hx hxi
    have h1 := line_bound hε hU hKU hF L i x hx hxi
    have hcu : Continuous fun s : ℝ => Function.update x i s :=
      continuous_const.update i continuous_id
    have hA : ∀ N, ContinuousOn (fun s => ‖pd N F (Function.update x i s)‖ ^ 2) (Set.Icc (0 : ℝ) ε) :=
      fun N => (((hcont N).comp hcu.continuousOn fun s hs => update_mem_cube hx i hs).norm).pow 2
    have hconv : ∀ N, ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) ε, ‖pd N F (Function.update x i s)‖ ^ 2)
        = ∫⁻ s in Set.Icc (0 : ℝ) ε, Gf N (Function.update x i s) := by
      intro N
      rw [ofReal_integral_eq_lintegral_ofReal ((hA N).integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall fun _ => by positivity)]
      refine setLIntegral_congr_fun measurableSet_Icc ?_
      intro s hs
      simp only [hGf]
      rw [Set.indicator_of_mem (update_mem_cube hx i hs)]
    have hGx : Gf L x = ENNReal.ofReal (‖pd L F x‖ ^ 2) := by
      simp only [hGf]
      rw [Set.indicator_of_mem hx]
    have hAnn : ∀ N, 0 ≤ ∫ s in Set.Icc (0 : ℝ) ε, ‖pd N F (Function.update x i s)‖ ^ 2 :=
      fun N => integral_nonneg fun _ => by positivity
    rw [hGx, ← hconv, ← hconv]
    calc ENNReal.ofReal (‖pd L F x‖ ^ 2)
        ≤ ENNReal.ofReal ((2 / ε) * (∫ s in Set.Icc (0 : ℝ) ε, ‖pd L F (Function.update x i s)‖ ^ 2)
          + (2 * ε) * ∫ s in Set.Icc (0 : ℝ) ε, ‖pd (i :: L) F (Function.update x i s)‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (c0 * (∫ s in Set.Icc (0 : ℝ) ε, ‖pd L F (Function.update x i s)‖ ^ 2)
          + c0 * ∫ s in Set.Icc (0 : ℝ) ε, ‖pd (i :: L) F (Function.update x i s)‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : 2 / ε ≤ c0 := by simp only [hc0def]; have : 0 < 2 * ε := by positivity
                                     linarith
          have e2 : 2 * ε ≤ c0 := by simp only [hc0def]; have : 0 < 2 / ε := by positivity
                                     linarith
          have := mul_le_mul_of_nonneg_right e1 (hAnn L)
          have := mul_le_mul_of_nonneg_right e2 (hAnn (i :: L))
          linarith
      _ = _ := by
          rw [ENNReal.ofReal_add (mul_nonneg hc0 (hAnn _)) (mul_nonneg hc0 (hAnn _)),
            ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc0]
  have hb := marg_bound ε (ENNReal.ofReal c0) Gf hm K
    (fun x hx i s hs => update_mem_cube hx i hs) H (Finset.univ : Finset ι).toList
    (Finset.nodup_toList _) [] 0 ⟨le_rfl, fun _ => hε.le⟩ (by simp)
  have hpi : Measure.pi (fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc 0 ε))
      = (volume : Measure (ι → ℝ)).restrict K := by
    have hK' : K = Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) ε) :=
      (Set.pi_univ_Icc (0 : ι → ℝ) (fun _ => ε)).symm
    rw [hK', volume_pi, Measure.restrict_pi_pi]
  have hnn : ∀ M : List ι, 0 ≤ ∫ t in K, ‖pd M F t‖ ^ 2 :=
    fun M => integral_nonneg fun _ => by positivity
  have hmarg : ∀ M : List ι,
      (∫⋯∫⁻_(Finset.univ : Finset ι).toList.toFinset, Gf (M ++ [])
        ∂(fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc 0 ε))) 0
      = ENNReal.ofReal (∫ t in K, ‖pd M F t‖ ^ 2) := by
    intro M
    have hint : IntegrableOn (fun t => ‖pd M F t‖ ^ 2) K :=
      (((hcont M).norm).pow 2).integrableOn_compact hKc
    rw [Finset.toList_toFinset, ← lintegral_eq_lmarginal_univ, hpi, List.append_nil,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ => by positivity)]
    simp only [hGf]
    rw [lintegral_indicator hKm, Measure.restrict_restrict hKm, Set.inter_self]
  have hG0 : Gf [] 0 = ENNReal.ofReal (‖F 0‖ ^ 2) := by
    simp only [hGf]
    rw [Set.indicator_of_mem (show (0 : ι → ℝ) ∈ K from ⟨le_rfl, fun _ => hε.le⟩), pd_nil]
  simp_rw [hmarg] at hb
  rw [hG0, ← ENNReal.ofReal_sum_of_nonneg (fun M _ => hnn M)] at hb
  have h2c : (2 * ENNReal.ofReal c0) ^ (Finset.univ : Finset ι).toList.length
      = ENNReal.ofReal ((2 * c0) ^ (Finset.univ : Finset ι).toList.length) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [h2c, ← ENNReal.ofReal_mul (by positivity)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun M _ => hnn M))).mp hb
end GlobalTheory.CompanionTheory.SobCube
