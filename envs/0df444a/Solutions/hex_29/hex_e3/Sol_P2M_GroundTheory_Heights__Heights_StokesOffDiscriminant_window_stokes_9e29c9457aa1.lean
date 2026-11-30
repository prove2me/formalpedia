-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_window_stokes_9e29c9457aa1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:30:01.285048+00:00
-- url     : https://prove2.me/submissions/d662f89d-39c0-45f6-b431-31a71ecf5e5e

import Mathlib
import Definitions.hex_73.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOffDiscriminant
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Theorems.hex_1b.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_sheetSum_window_d6119a75072f
import Theorems.hex_e3.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_fam_comp_6096efaf6c1c
import Theorems.hex_ed.hex_17.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_contDiffOn_comp_section_a91a7dee72e2
import Theorems.hex_a3.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_sheetTerm_weight_window_dd35cc3747df
import Theorems.hex_f2.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_sheetTerm_cons_window_a573806b344c
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e
import Theorems.hex_76.hex_e1.Thm_ReciprocityTheory_AnForm_A_parts_thm
import Theorems.hex_88.hex_1e.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_congr_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.StokesOffDiscriminant
variable {n D : ℕ}
namespace GroundTheory.Heights₂.Heights.StokesOffDiscriminant
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (D + 1)) (Fin n) ℂ}
    {s : (Fin (D + 1) → ℂ) → Fin n → ℂ} {V : Set (Fin (D + 1) → ℂ)} {W : Set (Fin n → ℂ)}
    (hV : IsOpen V) (hsd : DifferentiableOn ℂ s V) (hsec : ∀ y ∈ V, A *ᵥ s y = y ∧ s y ∈ zeroSet J)
    (hW : ∀ x ∈ zeroSet J ∩ W, A *ᵥ x ∈ V ∧ IsSheetAt J A x s) (f G : (Fin n → ℂ) → ℝ)
    (φ : Fin D → (Fin n → ℂ) → ℝ) (hf : SmoothNear (zeroSet J) f) (hG : SmoothNear (zeroSet J) G)
    (hφ : ∀ i, SmoothNear (zeroSet J) (φ i)) (hfc : HasCompactSupport f) (hfW : tsupport f ⊆ W) :
    chartInt J A f (vecCons G φ) = chartInt J A G (vecCons f φ) ∧
      Integrable (chartDens J A f (vecCons G φ)) ∧ Integrable (chartDens J A G (vecCons f φ)) := by
  have hsZ : ∀ y ∈ V, s y ∈ zeroSet J := fun y hy => (hsec y hy).2
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hvV : ContDiffOn ℝ ∞ (V.indicator (f ∘ s)) V :=
    (contDiffOn_comp_section hf hV hsd hsZ).congr fun y hy => Set.indicator_of_mem hy _
  have hAc : Continuous fun z : Fin n → ℂ => A *ᵥ z := by fun_prop
  have hCc : IsCompact ((fun x => A *ᵥ x) '' (tsupport f ∩ zeroSet J)) :=
    (hfc.inter_right (SheetSumMeasurable.isClosed_zeroSet J)).image hAc
  have hCV : (fun x => A *ᵥ x) '' (tsupport f ∩ zeroSet J) ⊆ V := by
    rintro _ ⟨x, ⟨hxf, hxZ⟩, rfl⟩
    exact (hW x ⟨hxZ, hfW hxf⟩).1
  have hvC : tsupport (V.indicator (f ∘ s)) ⊆ (fun x => A *ᵥ x) '' (tsupport f ∩ zeroSet J) := by
    refine closure_minimal (fun y hy => ?_) hCc.isClosed
    by_cases hyV : y ∈ V
    · rw [Function.mem_support, Set.indicator_of_mem hyV] at hy
      exact ⟨s y, ⟨subset_tsupport f hy, hsZ y hyV⟩, (hsec y hyV).1⟩
    · exact absurd (Set.indicator_of_notMem hyV _) hy
  have hyp : ReciprocityTheory.AnForm.A.PartsHyp (fun k => φ k ∘ s) (V.indicator (f ∘ s)) (G ∘ s) V :=
    ⟨hV, hvV.of_le h3, hCc.of_isClosed_subset (isClosed_tsupport _) hvC, hvC.trans hCV,
      (contDiffOn_comp_section hG hV hsd hsZ).of_le h3,
      fun i => (contDiffOn_comp_section (hφ i) hV hsd hsZ).of_le h3⟩
  obtain ⟨i1, i2, -, -, hsym⟩ := ReciprocityTheory.AnForm.A.parts_thm D _ _ _ V hyp
  have hL : chartDens J A f (vecCons G φ) = V.indicator (fun z => V.indicator (f ∘ s) z *
      ReciprocityTheory.AnForm.maDens (Fin.cons (G ∘ s) (fun k => φ k ∘ s)) z) := by
    funext y
    rw [chartDens, sheetSum_window (sheetTerm_weight_window hsec hW f hfW _ y)]
    by_cases hyV : y ∈ V
    · rw [Set.indicator_of_mem hyV, Set.indicator_of_mem hyV, Set.indicator_of_mem hyV, fam_comp]
      rfl
    · rw [Set.indicator_of_notMem hyV, Set.indicator_of_notMem hyV]
  have hR : chartDens J A G (vecCons f φ) = V.indicator (fun z => (G ∘ s) z *
      ReciprocityTheory.AnForm.maDens (Fin.cons (V.indicator (f ∘ s)) (fun k => φ k ∘ s)) z) := by
    funext y
    rw [chartDens, sheetSum_window (sheetTerm_cons_window hV hsd hsec hW f G hfW φ y)]
    by_cases hyV : y ∈ V
    · rw [Set.indicator_of_mem hyV, Set.indicator_of_mem hyV, fam_comp]
      congr 1
      refine ReciprocityTheory.AnForm.M.PLAux.maDens_congr_germ fun k => ?_
      refine Fin.cases ?_ (fun k => ?_) k
      · simp only [Fin.cons_zero]
        filter_upwards [hV.mem_nhds hyV] with z hz
        rw [Set.indicator_of_mem hz]
      · simp only [Fin.cons_succ]
        exact EventuallyEq.rfl
    · rw [Set.indicator_of_notMem hyV, Set.indicator_of_notMem hyV]
  refine ⟨?_, ?_, ?_⟩
  · unfold chartInt
    rw [hL, hR, integral_indicator hV.measurableSet, integral_indicator hV.measurableSet]
    exact hsym.symm
  · rw [hL]
    exact (integrable_indicator_iff hV.measurableSet).2 i1
  · rw [hR]
    exact (integrable_indicator_iff hV.measurableSet).2 i2
end GroundTheory.Heights₂.Heights.StokesOffDiscriminant
