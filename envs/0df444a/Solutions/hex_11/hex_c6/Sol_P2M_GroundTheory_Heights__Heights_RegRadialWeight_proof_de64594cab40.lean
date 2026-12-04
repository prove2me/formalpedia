-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RegRadialWeight_proof_de64594cab40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:15:27.958344+00:00
-- url     : https://prove2.me/submissions/8ce1e6e4-5c37-4168-8783-c03f07184855

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_4d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegRadialWeight
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_42.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRadialPrimitive
import Definitions.hex_a4.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensLogPow
import Definitions.hex_d2.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensChain
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_98.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionCluster
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_3e.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegRadialWeight
import Theorems.hex_45.hex_74.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_hasCompactSupport_radial_9dbe1033b1d5
import Theorems.hex_40.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_norm_chartDens_le_6c280917503f
import Theorems.hex_a3.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_maDens_const_position_e3c27b55c2f0
import Theorems.hex_d3.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_chartDens_eq_0d3c2a01d3ad
import Theorems.hex_db.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_smoothNear_cons_f02fa6bee973
import Theorems.hex_16.hex_13.Thm_P2M_GroundTheory_Heights__Heights_ChartMassCompact_proof_637e1cfa7406
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_9a.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FiniteProjectionCluster_proof_477bb4961448
import Theorems.hex_0d.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_proof_36490bd2ce50
import Theorems.hex_64.hex_64.Thm_P2M_GroundTheory_Heights__Heights_CutOffGradient_proof_81aaa98bdfc1
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_a5.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModelProper_proof_63b250feae60
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_80.hex_45.Thm_P2M_GroundTheory_Heights__Heights_MaDensChain_proof_02ae5b013220
import Theorems.hex_73.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_MaDensLeibniz_proof_683f795c1327
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_72.hex_49.Thm_P2M_GroundTheory_Heights__Heights_contDiff_euclPot_53e03a97724f
import Theorems.hex_05.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_contDiff_logReg_5c8a3bcec6de
import Theorems.hex_50.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_radialTransform_eq_zero_of_const_e9745533580f
import Theorems.hex_77.hex_99.Thm_P2M_GroundTheory_Heights__Heights_radialTransform_zero_8648fc13e3f6
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3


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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open RegRadialWeight
namespace GroundTheory.Heights₂.Heights
namespace RegRadialWeight
theorem _root_.solution (hS : StokesOnChart.Statement) (hM : ChartMassCompact.Statement)
    (hRP : RadialPrimitive.Statement) (hLP : MaDensLogPow.Statement) : RegRadialWeight.Statement := by
  intro n d J A u ε x a t₀ T hJ hd hA hε ha ht₀ hconst hT hint
  cases d with
  | zero =>
    have h : (fun _ : Fin 0 => (euclPot : (Fin n → ℂ) → ℝ)) = fun _ : Fin 0 => logDistSq x :=
      funext fun i => i.elim0
    rw [h, radialTransform_zero]
  | succ e =>
    obtain ⟨Q, hQ, ⟨R, hR⟩, hQ0, hQ0', hQt⟩ := hRP e a t₀ T ha ht₀ hconst hT hint
    have hQ2 : ContDiff ℝ 2 Q := hQ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hψ : ContDiff ℝ ∞ (fun z : Fin n → ℂ => euclPot (z - x)) :=
      (contDiff_euclPot n).comp (contDiff_id.sub contDiff_const)
    have hQψ : ContDiff ℝ ∞ (fun z : Fin n → ℂ => Q (euclPot (z - x))) := hQ.comp hψ
    have hcsQ := hasCompactSupport_radial x Q R hR
    have hcsa := hasCompactSupport_radial x a T hT
    have hb0 : radialTransform (e + 1) a 0 = 0 :=
      radialTransform_eq_zero_of_const e a hconst ⟨le_refl 0, ht₀.le⟩
    have hsE : ∀ i : Fin e, SmoothNear (zeroSet J) ((fun _ => euclPot) i) :=
      fun _ => smoothNear_of_contDiff (contDiff_euclPot n)
    have hsE' : ∀ i : Fin (e + 1), SmoothNear (zeroSet J) ((fun _ => euclPot) i) :=
      fun _ => smoothNear_of_contDiff (contDiff_euclPot n)
    have hsg : SmoothNear (zeroSet J) (logReg u ε) := smoothNear_of_contDiff (contDiff_logReg u hε)
    have hsφ := smoothNear_cons hsg hsE
    have hsφ₁ := smoothNear_cons (smoothNear_of_contDiff hQψ) hsφ
    have hsφ₂ := smoothNear_cons hsg hsE'

    have hSt := hS n (e + 1) J A (fun z => Q (euclPot (z - x))) (fun _ => 1)
      (vecCons (logReg u ε) fun _ : Fin e => euclPot) hJ hd hA (smoothNear_of_contDiff hQψ)
      (smoothNear_of_contDiff contDiff_const) hsφ (Or.inl hcsQ)
    have hzero : ∫ y, chartDens J A (fun _ => 1)
        (vecCons (fun z => Q (euclPot (z - x))) (vecCons (logReg u ε) fun _ : Fin e => euclPot)) y = 0 := by
      have h0 : ∀ y, chartDens J A (fun z => Q (euclPot (z - x)))
          (vecCons (fun _ => (1 : ℝ)) (vecCons (logReg u ε) fun _ : Fin e => euclPot)) y = 0 := by
        intro y
        have hterm : ∀ x' (s : (Fin (e + 1 + 1) → ℂ) → Fin n → ℂ),
            Q (euclPot (x' - x)) * maDens (fun k => (vecCons (fun _ => (1 : ℝ))
              (vecCons (logReg u ε) fun _ : Fin e => euclPot)) k ∘ s) y = 0 := by
          intro x' s
          rw [maDens_const_position 1 _ s y, mul_zero]
        unfold chartDens sheetSum
        simp [hterm]
      unfold chartInt at hSt
      rw [← hSt]
      simp [h0]

    have hint1 : Integrable (chartDens J A (fun _ => 1)
        (vecCons (fun z => Q (euclPot (z - x))) (vecCons (logReg u ε) fun _ : Fin e => euclPot))) :=
      (hM n (e + 1 + 1) J A _ _ hJ hd hA continuousOn_const hsφ₁ (Or.inr ⟨0, hcsQ⟩)).mono'
        ((SheetSumMeasurable.proof n (e + 1 + 1) J A _ _ hJ hd hA measurable_const hsφ₁).1.aestronglyMeasurable)
        (Eventually.of_forall fun y => norm_chartDens_le J A hA _ _ y)
    have hint2 : Integrable (chartDens J A (fun z => a (euclPot (z - x)))
        (vecCons (logReg u ε) fun _ : Fin (e + 1) => euclPot)) :=
      (hM n (e + 1 + 1) J A _ _ hJ hd hA (ha.continuous.comp hψ.continuous).continuousOn hsφ₂
        (Or.inl hcsa)).mono'
        ((SheetSumMeasurable.proof n (e + 1 + 1) J A _ _ hJ hd hA
          (ha.continuous.comp hψ.continuous).measurable hsφ₂).1.aestronglyMeasurable)
        (Eventually.of_forall fun y => norm_chartDens_le J A hA _ _ y)
    have hpt := chartDens_eq hLP J A hA x (logReg u ε) Q a (radialTransform (e + 1) a) hQ2 hQ0 hQ0' hb0 hQt
    calc ∫ y, chartDens J A (fun z => a (euclPot (z - x))) (vecCons (logReg u ε) fun _ => euclPot) y
        = (∫ y, chartDens J A (fun z => a (euclPot (z - x))) (vecCons (logReg u ε) fun _ => euclPot) y) -
            ∫ y, chartDens J A (fun _ => 1)
              (vecCons (fun z => Q (euclPot (z - x))) (vecCons (logReg u ε) fun _ : Fin e => euclPot)) y := by
          rw [hzero, sub_zero]
      _ = ∫ y, (chartDens J A (fun z => a (euclPot (z - x))) (vecCons (logReg u ε) fun _ => euclPot) y -
            chartDens J A (fun _ => 1)
              (vecCons (fun z => Q (euclPot (z - x))) (vecCons (logReg u ε) fun _ : Fin e => euclPot)) y) :=
          (integral_sub hint2 hint1).symm
      _ = _ := by
          congr 1
          funext y
          exact (hpt y).symm
end RegRadialWeight
end GroundTheory.Heights₂.Heights
