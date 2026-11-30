-- Prove2me | Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:06:42.466053+00:00
-- url     : https://prove2.me/theorems/1337ff5c-031e-5b7c-9426-1f3297f58716
-- title:
--   Summable Set Integral Of Summable Norm
-- statement:
--   Definitions and structural lemmas for Summable Set Integral Of Summable Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SummableSetIntegralOfSummableNorm.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW
theorem summable_setIntegral_of_summable_norm {I Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    (D : I → Set Y) (f : I → Y → ℂ) (h : Summable fun i => ∫ y in D i, ‖f i y‖ ∂ν) :
    Summable fun i => ∫ y in D i, f i y ∂ν := by

  exact Summable.of_norm_bounded h fun i => norm_integral_le_integral_norm _
def finiteRankDomain {I Y : Type} [MeasurableSpace Y] (ν : Measure Y) (D : I → Set Y) {m : ℕ}
    (t : Fin m → I → Y → ℂ) : Submodule ℂ (Fin m → ℂ) where
  carrier := {v | (∀ i, IntegrableOn (fun y => ∑ j, v j * t j i y) (D i) ν) ∧
    Summable fun i => ∫ y in D i, ‖∑ j, v j * t j i y‖ ∂ν}
  zero_mem' := by
    refine ⟨fun i => ?_, ?_⟩
    · simp
    · simp
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    have key : ∀ i y, ∑ j, (v + w) j * t j i y = ∑ j, v j * t j i y + ∑ j, w j * t j i y := by
      intro i y
      simp [add_mul, Finset.sum_add_distrib]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [key]
      exact (hv i).add (hw i)
    · simp only [key]
      refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun y => norm_nonneg _)
        (fun i => ?_) (hv'.add hw')
      rw [← integral_add (hv i).norm (hw i).norm]
      exact integral_mono ((hv i).add (hw i)).norm ((hv i).norm.add (hw i).norm)
        (fun y => norm_add_le _ _)
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    have key : ∀ i y, ∑ j, (c • v) j * t j i y = c * ∑ j, v j * t j i y := by
      intro i y
      simp [Finset.mul_sum, mul_assoc]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [key]
      exact (hv i).const_mul c
    · simp only [key, norm_mul, integral_const_mul]
      exact hv'.mul_left _
noncomputable def finiteRankFunctional {I Y : Type} [MeasurableSpace Y] (ν : Measure Y)
    (D : I → Set Y) {m : ℕ} (t : Fin m → I → Y → ℂ) : finiteRankDomain ν D t →ₗ[ℂ] ℂ where
  toFun v := ∑' i, ∫ y in D i, ∑ j, v.1 j * t j i y ∂ν
  map_add' := by
    rintro ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
    have key : ∀ i y, ∑ j, (v + w) j * t j i y = ∑ j, v j * t j i y + ∑ j, w j * t j i y := by
      intro i y
      simp [add_mul, Finset.sum_add_distrib]
    show ∑' i, ∫ y in D i, ∑ j, (v + w) j * t j i y ∂ν
      = ∑' i, ∫ y in D i, ∑ j, v j * t j i y ∂ν + ∑' i, ∫ y in D i, ∑ j, w j * t j i y ∂ν
    rw [← Summable.tsum_add (summable_setIntegral_of_summable_norm ν D _ hv')
      (summable_setIntegral_of_summable_norm ν D _ hw')]
    refine tsum_congr fun i => ?_
    simp only [key]
    exact integral_add (hv i) (hw i)
  map_smul' := by
    rintro c ⟨v, hv⟩
    have key : ∀ i y, ∑ j, (c • v) j * t j i y = c * ∑ j, v j * t j i y := by
      intro i y
      simp [Finset.mul_sum, mul_assoc]
    show ∑' i, ∫ y in D i, ∑ j, (c • v) j * t j i y ∂ν
      = c * ∑' i, ∫ y in D i, ∑ j, v j * t j i y ∂ν
    simp only [key, integral_const_mul]
    exact tsum_mul_left
end GlobalTheory.SW


