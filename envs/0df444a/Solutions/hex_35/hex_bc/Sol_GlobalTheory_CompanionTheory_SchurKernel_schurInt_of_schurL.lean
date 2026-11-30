-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchurKernel.schurInt_of_schurL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:56:14.276489+00:00
-- url     : https://prove2.me/submissions/609cfe04-3224-40ed-b004-c3730e27ac72

import Mathlib
import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_2c.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormRpowTwoNeTop
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_CompanionTheory_SchurKernel_lintegral_enorm_rpow_two_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurKernel
namespace GlobalTheory.CompanionTheory.SchurKernel
theorem _root_.solution : SchurL → SchurInt := by
  intro hS α _ ν _ k A hk hA hrow hcol g f hg hf
  have hkm : AEStronglyMeasurable (fun p : α × α => k p.1 p.2) (ν.prod ν) :=
    hk.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun p : α × α => g p.1) (ν.prod ν) := hg.1.comp_fst
  have hfm : AEStronglyMeasurable (fun p : α × α => f p.2) (ν.prod ν) := hf.1.comp_snd
  have hm : AEStronglyMeasurable (fun p : α × α => g p.1 * k p.1 p.2 * f p.2) (ν.prod ν) :=
    (hgm.mul hkm).mul hfm
  refine ⟨hm, ?_⟩
  set K : α → α → ℝ≥0∞ := fun x y => ‖k x y‖ₑ with hK
  have hKm : Measurable (Function.uncurry K) := hk.enorm
  have hFm : AEMeasurable (fun y => ‖f y‖ₑ) ν := hf.1.aemeasurable.enorm
  set h : α → ℝ≥0∞ := fun x => ∫⁻ y, K x y * ‖f y‖ₑ ∂ν with hh
  have hprod : AEMeasurable (fun p : α × α => K p.1 p.2 * ‖f p.2‖ₑ) (ν.prod ν) :=
    hKm.aemeasurable.mul hfm.enorm
  have hhm : AEMeasurable h ν := hprod.lintegral_prod_right'
  have hsch : ∫⁻ x, h x ^ 2 ∂ν ≤ A ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν :=
    hS α ν K A (fun y => ‖f y‖ₑ) hKm hFm hrow hcol
  have heq : ∫⁻ p, ‖g p.1 * k p.1 p.2 * f p.2‖ₑ ∂(ν.prod ν) = ∫⁻ x, ‖g x‖ₑ * h x ∂ν := by
    rw [lintegral_prod _ hm.enorm]
    refine lintegral_congr fun x => ?_
    simp only [hh, hK]
    rw [← lintegral_const_mul' _ _ enorm_ne_top]
    refine lintegral_congr fun y => ?_
    simp only [enorm_mul, mul_assoc]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.two_two)
    hg.1.aemeasurable.enorm hhm
  have hG : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ := lintegral_enorm_rpow_two_ne_top hg
  have hF : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤ := lintegral_enorm_rpow_two_ne_top hf
  have hH : ∫⁻ x, h x ^ (2 : ℝ) ∂ν ≠ ⊤ := by
    simp only [ENNReal.rpow_two] at hF ⊢
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) hF) hsch
  rw [HasFiniteIntegral, heq]
  refine lt_of_le_of_lt hhold (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hG
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hH
end GlobalTheory.CompanionTheory.SchurKernel
