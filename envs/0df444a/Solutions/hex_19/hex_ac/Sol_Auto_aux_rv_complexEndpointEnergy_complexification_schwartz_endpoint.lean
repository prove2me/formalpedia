-- Prove2me | solution 1 for Auto.aux_rv_complexEndpointEnergy_complexification_schwartz_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:24:23.561258+00:00
-- url     : https://prove2.me/submissions/42d70e5e-8e3c-4571-aba7-e9e61158ac88

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_d5.hex_98.Thm_Auto_aux_rv_complexEndpointEnergy_complexification_schwartz
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n J : ℕ} (hn : 2 ≤ n) (t : Fin (J + 1) → ℝ) (htpos : ∀ j, 0 < t j)
    (π : Equiv.Perm (Fin n)) (f : Fin n → SchwartzMap (rteRealVector n) ℂ)
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x) ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (mainEndpointExponent n (π i)) volume ^ 2 := by
  have hcomplex := aux_rv_complexEndpointEnergy_complexification_schwartz hn
    (fun i ↦ mainEndpointExponent n (π i)) t htpos f
    (ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J)) hreal
  simpa [C_interpolated_real_variable_estimate, ENNReal.ofReal_mul, mul_assoc] using hcomplex
end Auto
