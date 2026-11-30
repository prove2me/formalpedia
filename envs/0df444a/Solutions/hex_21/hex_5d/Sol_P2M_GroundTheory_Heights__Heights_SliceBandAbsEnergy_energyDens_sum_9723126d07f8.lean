-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBandAbsEnergy_energyDens_sum_9723126d07f8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:49:54.184135+00:00
-- url     : https://prove2.me/submissions/b366bb0e-01a1-480d-8621-a984c0b1e61e

import Mathlib
import Definitions.hex_c8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceTubeBandAbsEnergy
import Definitions.hex_e4.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandEnergy
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_8f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBandAbsEnergy
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_fe.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceBandEnergy_chartDens_energy_9946afa6fa29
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
variable {n e : ℕ}
open Classical
namespace GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
theorem _root_.solution (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {ℓ : Fin n → ℂ}
    {A : Matrix (Fin (e + 1)) (Fin n) ℂ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℝ)
    {y : Fin (e + 1) → ℂ} (hfin : (fibre (J ⊔ Ideal.span {linForm ℓ - 1}) A y).Finite) :
    chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => ∑ k ∈ s, f k x)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => (∑ k ∈ s, f k x) * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y =
    ∑ k ∈ s, (chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (f k)
        (vecCons (fun x => Real.log (h.dualNorm x) ^ 2 / 2) fun _ x => Real.log (h.dualNorm x)) y -
      chartDens (J ⊔ Ideal.span {linForm ℓ - 1}) A (fun x => f k x * Real.log (h.dualNorm x))
        (fun _ x => Real.log (h.dualNorm x)) y) := by
  have e0 := SliceBandEnergy.chartDens_energy h (fun x => ∑ k ∈ s, f k x) hfin
  beta_reduce at e0
  rw [e0, Finset.sum_congr rfl fun k _ => SliceBandEnergy.chartDens_energy h (f k) hfin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [Finset.sum_mul]
  · simp
end GroundTheory.Heights₂.Heights.SliceBandAbsEnergy
