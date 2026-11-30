-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.far_est
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:45:28.558146+00:00
-- url     : https://prove2.me/submissions/5cc7037b-5219-470a-9f54-b10db47902e5

import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Definitions.hex_47.hex_ce.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_AbsoluteL2OfLineChain
import Theorems.hex_1e.hex_05.Thm_CompanionTheory_RgExh_Dec_L_AB_far_real
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_5e.hex_93.Thm_CompanionTheory_RgExh_Dec_L_AB_continuous_hs
import Theorems.hex_eb.hex_d8.Thm_CompanionTheory_RgExh_Dec_L_AB_hs_mul_K
import Theorems.hex_47.hex_e9.Thm_CompanionTheory_RgExh_Dec_L_AB_line_cont
import Theorems.hex_9c.hex_0a.Thm_CompanionTheory_RgExh_Dec_L_AB_line_est
import Theorems.hex_a6.hex_02.Thm_CompanionTheory_RgExh_Dec_L_AB_one_le_hs
import Theorems.hex_15.hex_4a.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_inv
import Theorems.hex_50.hex_a5.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_le
import Theorems.hex_6f.hex_e2.Thm_CompanionTheory_RgExh_Dec_L_AB_psiK_meas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e6.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_continuous_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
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
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (hLC : LineChain) (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (hn : 0 < n) (s : ℝ) (hs : s ≤ 0) (hL : ∀ f ∈ S, LevelF ε f s)
    (c'' : ℝ) (hc0 : 0 < c'') (hc1 : c'' ≤ 1) (j : Fin m) (hz : ∀ z ∈ Z j, z.re ≠ -(r j + s + c''))
    (U : Set (S7.UJ ε)) (hUm : MeasurableSet U) (hUK : ∀ g (k : S7.KG ε), g ∈ U → g * (k : S7.UJ ε) ∈ U)
    (hUτ : ∀ x : PSub ε (A j), (x : S7.UJ ε) ∈ U → c₁ * Real.log (Formalism.REAL.hs (S7.toM (x : S7.UJ ε))) ≤ τ j x)
    (R₂ : ℝ) (hR₂ : 1 ≤ R₂) (hR₂' : 1 ≤ c₁ * Real.log R₂) (w : ℝ) (hw1 : s ≤ w) (hw2 : w ≤ s + 2 * c₁ * c'')
    (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (hf : f ∈ S) :
    ∫⁻ g : S7.UJ ε, (U ∩ {g | R₂ < Formalism.REAL.hs (S7.toM g)}).indicator (fun g => PsiK ε f w (S7.toM g)) g ∂Measure.haar < ⊤ := by
  classical
  set V : Set (S7.UJ ε) := U ∩ {g | R₂ < Formalism.REAL.hs (S7.toM g)} with hV
  have hVm : MeasurableSet V :=
    hUm.inter (measurableSet_lt measurable_const ((continuous_hs.comp (S7.continuous_toM ε)).measurable))
  have hinj : Function.Injective (fun g : S7.UJ ε => S7.toM g) := (S7.isClosedEmbedding_toM ε).injective
  set F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := ((fun g : S7.UJ ε => S7.toM g) '' V).indicator (PsiK ε f w) with hFdef
  have hF : ∀ g : S7.UJ ε, F (S7.toM g) = V.indicator (fun g => PsiK ε f w (S7.toM g)) g := by
    intro g
    by_cases hg : g ∈ V
    · rw [Set.indicator_of_mem hg, hFdef, Set.indicator_of_mem (Set.mem_image_of_mem _ hg)]
    · rw [Set.indicator_apply, if_neg hg, hFdef, Set.indicator_apply, if_neg]
      rintro ⟨g', hg', he⟩
      exact hg (hinj he ▸ hg')
  have hFm : Measurable fun g : S7.UJ ε => F (S7.toM g) := by
    rw [show (fun g : S7.UJ ε => F (S7.toM g)) = V.indicator (fun g => PsiK ε f w (S7.toM g)) from funext hF]
    exact (psiK_meas f w (H.cont f hf)).indicator hVm
  have hFK : ∀ (g : S7.UJ ε) (k : S7.KG ε), F (S7.toM g * S7.toMK k) = F (S7.toM g) := by
    intro g k
    have e : S7.toM g * S7.toMK k = S7.toM (g * (k : S7.UJ ε)) := rfl
    have hsk : Formalism.REAL.hs (S7.toM (g * (k : S7.UJ ε))) = Formalism.REAL.hs (S7.toM g) := hs_mul_K _ k
    have hmem : g * (k : S7.UJ ε) ∈ V ↔ g ∈ V := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have := hUK _ k⁻¹ h1
          simpa [mul_assoc] using this
        · show R₂ < Formalism.REAL.hs (S7.toM g)
          have h2' : R₂ < Formalism.REAL.hs (S7.toM (g * (k : S7.UJ ε))) := h2
          rw [hsk] at h2'
          exact h2'
      · rintro ⟨h1, h2⟩
        refine ⟨hUK g k h1, ?_⟩
        show R₂ < Formalism.REAL.hs (S7.toM (g * (k : S7.UJ ε)))
        rw [hsk]
        exact h2
    rw [e, hF, hF]
    by_cases hg : g ∈ V
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hmem.2 hg)]
      exact psiK_inv f w g k
    · rw [Set.indicator_apply, if_neg (fun h => hg (hmem.1 h)), Set.indicator_apply, if_neg hg]
  obtain ⟨T, Cf, hTS, hd⟩ := H.dom f hf
  have hle := fun h (hh : h ∈ T) => line_est hLC H hn s hs hL c'' hc0 hc1 j hz h (hTS h hh)
  choose! Ψ K hKT hΨm hΨK hΨi hΨae using hle
  set Kr : ℝ := C ^ (-s) * Real.exp (2 * c'') with hKr
  set Ψt : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞ := fun X => ∑ h ∈ T, Ψ h X with hΨt
  have hΨtm : Measurable fun g : S7.UJ ε => Ψt (S7.toM g) := Finset.measurable_sum _ fun h hh => hΨm h hh
  have hΨtK : ∀ (g : S7.UJ ε) (k : S7.KG ε), Ψt (S7.toM g * S7.toMK k) = Ψt (S7.toM g) :=
    fun g k => Finset.sum_congr rfl fun h hh => hΨK h hh g k
  have hΨti : ∫⁻ g : S7.UJ ε, Ψt (S7.toM g) ∂Measure.haar < ⊤ := by
    rw [lintegral_finsetSum _ (fun h hh => hΨm h hh)]
    exact ENNReal.sum_lt_top.2 fun h hh => hΨi h hh
  obtain ⟨κ, hκ0, hκT, hform⟩ := H.formula j
  set slab : Set (PSub ε (A j)) := {x : PSub ε (A j) | τ j x ∈ Set.Ico 0 1} with hslabdef
  have hslab : MeasurableSet slab :=
    ((H.tauCont j).measurable.comp measurable_subtype_coe) measurableSet_Ico
  have hJ : ∫⁻ x in slab,
      (∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))) ∂(ν j) < ⊤ := by
    have e := hform Ψt hΨtm hΨtK
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top hκ0] at e
    rw [e] at hΨti
    exact lt_irrefl _ hΨti
  have inner : ∀ x : PSub ε (A j), τ j x ∈ Set.Ico 0 1 →
      ∫⁻ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) ≤
        ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T,
          ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)) := by
    intro x hx
    have hb : 1 ≤ Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) := one_le_hs hn _
    have pt : ∀ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) ≤
        (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T,
          ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) * (‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)))) t := by
      intro t
      obtain ⟨y, hy, hτy⟩ := H.lines j x t
      have hFy : F (S7.toM (x : S7.UJ ε) * aT (A j) t) = V.indicator (fun g => PsiK ε f w (S7.toM g)) (y : S7.UJ ε) := by
        rw [← hy]; exact hF _
      rw [hFy]
      by_cases hyV : (y : S7.UJ ε) ∈ V
      · obtain ⟨hyU, hyR⟩ := hyV
        have hyR' : R₂ < Formalism.REAL.hs (S7.toM (y : S7.UJ ε)) := hyR
        have hlog := hUτ y hyU
        have hτ1 : 1 < τ j y := by
          have hl : Real.log R₂ < Real.log (Formalism.REAL.hs (S7.toM (y : S7.UJ ε))) :=
            Real.log_lt_log (by linarith) hyR'
          have := mul_lt_mul_of_pos_left hl H.c1pos
          linarith
        have ht : 0 < t := by have := hx.2; linarith
        rw [Set.indicator_of_mem (show (y : S7.UJ ε) ∈ V from ⟨hyU, hyR⟩), Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        have hline := H.hsLine j x t hx.1 ht.le
        rw [← hy] at hline
        have hreal := far_real (Formalism.REAL.hs (S7.toM (y : S7.UJ ε))) (Formalism.REAL.hs (S7.toM (x : S7.UJ ε))) C c₁ s w c''
          (r j) t (τ j y) (τ j x) (by linarith) hb hline.1 hline.2 hlog hτy hx.2 H.c1pos hs hw1 hw2 hc0
        calc PsiK ε f w (S7.toM (y : S7.UJ ε)) * ENNReal.ofReal (Real.exp (2 * r j * t))
            ≤ (ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM (y : S7.UJ ε))‖ₑ ^ 2 *
                ENNReal.ofReal (Formalism.REAL.hs (S7.toM (y : S7.UJ ε)) ^ w)) * ENNReal.ofReal (Real.exp (2 * r j * t)) :=
              mul_le_mul_left (psiK_le f w T Cf hd y) _
          _ = ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM (y : S7.UJ ε))‖ₑ ^ 2 *
                ENNReal.ofReal (Formalism.REAL.hs (S7.toM (y : S7.UJ ε)) ^ w * Real.exp (2 * r j * t)) := by
              rw [mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc]
          _ ≤ ENNReal.ofReal Cf * ∑ h ∈ T, ‖h (S7.toM (y : S7.UJ ε))‖ₑ ^ 2 *
                ENNReal.ofReal (Kr * Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s * Real.exp (2 * (r j + s + c'') * t)) :=
              mul_le_mul_right (Finset.sum_le_sum fun h _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal hreal) _) _
          _ = _ := by
              rw [hy]
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (by positivity)]
              ring
      · rw [Set.indicator_apply, if_neg hyV, zero_mul]
        exact bot_le
    have hmeas : ∀ h ∈ T, Measurable fun t : ℝ => ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) *
        (‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t))) := by
      intro h hh
      have hc := line_cont H j x h (H.cont h (hTS h hh))
      exact measurable_const.mul ((hc.enorm.measurable.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable))
    calc ∫⁻ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))
        ≤ ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T,
          ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) * (‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t)))) t := lintegral_mono pt
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T,
          ENNReal.ofReal (Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ^ s) * (‖h (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 *
              ENNReal.ofReal (Real.exp (2 * (r j + s + c'') * t))) := lintegral_indicator measurableSet_Ioi _
      _ = _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
            lintegral_finsetSum _ hmeas]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set Kall : ℝ≥0∞ := ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T, K h with hKall_def
  have hKall : Kall ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.sum_ne_top.2 fun h hh => hKT h hh)
  have hae : ∀ᵐ (x : PSub ε (A j)) ∂((ν j).restrict slab),
      ∫⁻ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) ≤
        Kall * ∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) := by
    rw [ae_restrict_iff' hslab]
    have hall := (Filter.eventually_all_finset T).2 fun h hh => hΨae h hh
    filter_upwards [hall] with x hx hxs
    calc _ ≤ _ := inner x hxs
      _ ≤ ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T, K h *
            ∫⁻ t : ℝ, Ψ h (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) :=
          mul_le_mul_right (Finset.sum_le_sum fun h hh => hx h hh hxs) _
      _ ≤ ENNReal.ofReal Cf * ENNReal.ofReal Kr * ∑ h ∈ T, K h *
            ∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun h hh => mul_le_mul_right (lintegral_mono fun t => ?_) _) _
          exact mul_le_mul_left (Finset.single_le_sum (f := fun h => Ψ h (S7.toM (x : S7.UJ ε) * aT (A j) t))
            (fun _ _ => bot_le) hh) _
      _ = Kall * ∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t)) := by
          rw [hKall_def, ← Finset.sum_mul]; ring
  have hI : ∫⁻ x in slab,
      (∫⁻ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))) ∂(ν j) < ⊤ := by
    calc _ ≤ ∫⁻ x in slab,
          Kall * (∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))) ∂(ν j) :=
          lintegral_mono_ae hae
      _ = Kall * ∫⁻ x in slab,
          (∫⁻ t : ℝ, Ψt (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))) ∂(ν j) :=
          lintegral_const_mul' _ _ hKall
      _ < ⊤ := ENNReal.mul_lt_top hKall.lt_top hJ
  have e1 : (∫⁻ g : S7.UJ ε, V.indicator (fun g => PsiK ε f w (S7.toM g)) g ∂Measure.haar) =
      ∫⁻ g : S7.UJ ε, F (S7.toM g) ∂Measure.haar := by
    congr 1; funext g; exact (hF g).symm
  rw [e1, hform F hFm hFK]
  exact ENNReal.mul_lt_top hκT.lt_top hI
end CompanionTheory.RgExh.Dec.L.AB
