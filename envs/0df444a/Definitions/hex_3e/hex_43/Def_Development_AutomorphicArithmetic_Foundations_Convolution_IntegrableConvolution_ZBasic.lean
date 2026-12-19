-- Prove2me | Definitions.hex_3e.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ZBasic
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ZBasic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:24:19.590698+00:00
-- url     : https://prove2.me/theorems/3e43566d-7a34-54eb-a487-759193854b80
-- title:
--   ZBasic
-- statement:
--   Definitions and structural lemmas for ZBasic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/ZBasic.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_a3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_69.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigAdm
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped ComplexConjugate Classical
namespace UpperTheory.ConvolutionTheory.L1
section One
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
end One
section Grp
variable {G : Type} [Group G] [TopologicalSpace G]
theorem chr_one {J : Subgroup G} {χ : G → ℂ} (h : IsChr J χ) : χ 1 = 1 := by
  have h1 := h.2.2 1 J.one_mem 1 J.one_mem
  have h2 : χ 1 ≠ 0 := fun h0 => by
    have := h.2.1 1 J.one_mem
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [mul_one] at h1
  exact mul_left_cancel₀ h2 (by rw [← h1, mul_one])
def kerS (J : Subgroup G) (χ : G → ℂ) (h : IsChr J χ) : Subgroup G where
  carrier := {x | x ∈ J ∧ χ x = 1}
  one_mem' := ⟨J.one_mem, chr_one h⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨J.mul_mem ha hb, by rw [h.2.2 a ha b hb, ha', hb', one_mul]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨J.inv_mem ha, ?_⟩
    have h1 := h.2.2 a ha a⁻¹ (J.inv_mem ha)
    rwa [mul_inv_cancel, chr_one h, ha', one_mul, eq_comm] at h1
end Grp
section Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {n m : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
variable (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
end Two
section Three
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {n m : ℕ} {q : Pl F} {w₀ : PlacesOver E q}
end Three
end UpperTheory.ConvolutionTheory.L1


