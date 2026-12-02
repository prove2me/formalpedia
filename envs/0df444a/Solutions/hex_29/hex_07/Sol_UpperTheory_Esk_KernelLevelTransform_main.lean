-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:44.404295+00:00
-- url     : https://prove2.me/submissions/943cf1a8-1e82-4934-b382-6e31301cf706

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_7c.hex_3b.Thm_UpperTheory_Esk_KernelLevelTransform_kern_eq
import Theorems.hex_fa.hex_59.Thm_UpperTheory_Esk_KernelLevelTransform_tm_mk
import Theorems.hex_39.hex_08.Thm_UpperTheory_Esk_KernelLevelTransform_tm_aut
import Theorems.hex_c9.hex_8e.Thm_UpperTheory_Esk_KernelLevelTransform_tm_lev
import Theorems.hex_a5.hex_14.Thm_UpperTheory_Esk_KernelLevelTransform_bdd
import Theorems.hex_a6.hex_32.Thm_UpperTheory_Esk_KernelLevelTransform_cont
import Theorems.hex_ed.hex_e2.Thm_UpperTheory_Esk_KernelLevelTransform_hol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hB : B1b) (hC : B1c) (hS : KapSum) (hI : KapInt) : E4 := by
  intro F I Gf _ _ _ D hD k hk hc y
  refine ⟨fun x => ⟨cont D hD hB hC hS hI k hk y x, fun z v => hol D hD hB hC hS hI k hk y x z v⟩,
    fun γ z x => ?_, fun z x h => ?_, bdd D hD hB hC hS k hk y⟩
  · rw [kern_eq, kern_eq, ← Equiv.tsum_eq (Equiv.mulLeft (γ : PG F)), ← tsum_mul_left]
    refine tsum_congr fun δ => ?_
    refine (tm_mk D hB k hc y.1 y.2 _ _ (γ * δ.out) ?_).trans (tm_aut D hB k y.1 y.2 γ δ.out z x)
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rfl
  · rw [kern_eq, kern_eq, ← tsum_mul_left]
    exact tsum_congr fun δ => tm_lev D k y.1 y.2 δ.out z x h
end UpperTheory.Esk.KernelLevelTransform
