-- Prove2me | solution 1 for Auto.integral_prod_mul_conj_prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:54:58.927157+00:00
-- url     : https://prove2.me/submissions/45479bba-a189-4d75-a35f-5950eb06550e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_db.hex_cb.Thm_Auto_schwartzMul_apply
public import Theorems.hex_d3.hex_5e.Thm_Auto_support_fourier_schwartzMul_subset
public import Theorems.hex_4a.hex_65.Thm_Auto_integral_mul_conj_eq_zero_of_disjoint
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory ContinuousLinearMap
open scoped Pointwise Convolution
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
namespace Auto
theorem _root_.solution (a b c d : 𝓢(V, ℂ))
    {S₁ S₂ T₁ T₂ : Set V}
    (ha : Function.support (fun ξ : V ↦ (𝓕 a) ξ) ⊆ S₁)
    (hb : Function.support (fun ξ : V ↦ (𝓕 b) ξ) ⊆ S₂)
    (hc : Function.support (fun ξ : V ↦ (𝓕 c) ξ) ⊆ T₁)
    (hd : Function.support (fun ξ : V ↦ (𝓕 d) ξ) ⊆ T₂)
    (hdisj : Disjoint (S₁ + S₂) (T₁ + T₂)) :
    ∫ x, (a x * b x) * (starRingEnd ℂ) (c x * d x) = 0 := by
  have hab := support_fourier_schwartzMul_subset a b ha hb
  have hcd := support_fourier_schwartzMul_subset c d hc hd
  have hkey := integral_mul_conj_eq_zero_of_disjoint (schwartzMul a b) (schwartzMul c d)
    (Set.disjoint_of_subset hab hcd hdisj)
  rw [← hkey]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [schwartzMul_apply]
end Auto
