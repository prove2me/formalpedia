-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_maDens_sheet_6cb3c9a0f6fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:54.238243+00:00
-- url     : https://prove2.me/submissions/e37b4d89-c7f8-453a-af57-dbcd6e762c82

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous
import Theorems.hex_20.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsSq_nonneg_577eeb701de5
import Theorems.hex_b8.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_contDiffOn_fsSq_756c6d21a5cc
import Theorems.hex_9e.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_fsLogReg_eq_afb0f5ed3471
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_b2.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_analyticOnNhd_of_differentiableOn_d56f1b066651
import Theorems.hex_29.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_maDens_congr_of_eventuallyEq_290b4083a720
import Theorems.hex_55.hex_30.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_maDens_cons_comp_3e4f7e4fd8e2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceRegMassContinuous
theorem _root_.solution {D : ℕ} (h : HermNorm n) (u : Fin n → ℂ) {ε : ℝ} (hε : 0 < ε)
    (Φ : Fin D → (Fin (D + 1) → ℂ) → ℝ) {s : (Fin (D + 1) → ℂ) → Fin n → ℂ} {U : Set (Fin (D + 1) → ℂ)}
    {y : Fin (D + 1) → ℂ} (hU : IsOpen U) (hyU : y ∈ U) (hs : DifferentiableOn ℂ s U) (hs0 : s y ≠ 0) :
    ReciprocityTheory.AnForm.maDens (Fin.cons (fsLogReg h u ε ∘ s) Φ) y =
      coefA (fsSq h u (s y)) ε * ReciprocityTheory.AnForm.maDens (Fin.cons (fsSq h u ∘ s) Φ) y -
        coefB (fsSq h u (s y)) ε * ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => fsSq h u (s z) ^ 2 / 2) Φ) y := by
  have hsC : ContDiffAt ℂ 2 s y :=
    (IndefiniteRowSideFullHecke.ComplexSets.analyticOnNhd_of_differentiableOn hU hs y hyU).contDiffAt
  have hsc : ContDiffAt ℝ 2 s y := hsC.restrict_scalars ℝ
  have hψ : ContDiffAt ℝ 2 (fsSq h u ∘ s) y :=
    (((contDiffOn_fsSq h u).contDiffAt (isOpen_ne.mem_nhds hs0)).of_le (WithTop.coe_le_coe.mpr le_top)).comp y hsc
  have ht := fsSq_nonneg h u (s y)
  have hρ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε) / 2) ((fsSq h u ∘ s) y) :=
    ((Real.contDiffAt_log.mpr (by simp only [Function.comp]; positivity)).comp _
      (contDiffAt_id.add contDiffAt_const)).div_const 2
  have hev : (fsLogReg h u ε ∘ s) =ᶠ[𝓝 y] fun z => Real.log ((fsSq h u ∘ s) z + ε) / 2 := by
    filter_upwards [(hs.continuousOn.continuousAt (hU.mem_nhds hyU)).eventually_ne hs0] with z hz
    exact fsLogReg_eq h u ε hz
  have hd1 : deriv (fun t : ℝ => Real.log (t + ε) / 2) = fun t => (t + ε)⁻¹ / 2 := by
    funext t
    simp [deriv_div_const, deriv_comp_add_const, Real.deriv_log]
  have hd2 : deriv (fun t : ℝ => (t + ε)⁻¹ / 2) (fsSq h u (s y)) = -((fsSq h u (s y) + ε) ^ 2)⁻¹ / 2 := by
    simp [deriv_div_const, deriv_comp_add_const, deriv_inv]
  have hcg : ReciprocityTheory.AnForm.maDens (Fin.cons (fsLogReg h u ε ∘ s) Φ) y =
      ReciprocityTheory.AnForm.maDens (Fin.cons (fun z => Real.log ((fsSq h u ∘ s) z + ε) / 2) Φ) y := by
    refine IndefiniteRowSideFullHecke.ComplexSets.maDens_congr_of_eventuallyEq fun k => ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hev
    · exact EventuallyEq.rfl
  rw [hcg, SliceCutChain.maDens_cons_comp (fun t : ℝ => Real.log (t + ε) / 2) (fsSq h u ∘ s) Φ y hρ hψ, hd1]
  simp only [Function.comp, hd2]
  unfold coefA coefB
  ring
end GroundTheory.Heights₂.Heights.SliceRegMassContinuous
