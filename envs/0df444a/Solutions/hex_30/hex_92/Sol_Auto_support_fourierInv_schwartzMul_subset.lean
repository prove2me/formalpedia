-- Prove2me | solution 1 for Auto.support_fourierInv_schwartzMul_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:15.528127+00:00
-- url     : https://prove2.me/submissions/97e28139-6a70-444c-b4f7-262e3ca48b1e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_a6.hex_03.Thm_Auto_fourierInv_schwartzMul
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
theorem _root_.solution (a b : 𝓢(V, ℂ)) {S T : Set V}
    (ha : Function.support (fun x : V ↦ (𝓕⁻ a) x) ⊆ S)
    (hb : Function.support (fun x : V ↦ (𝓕⁻ b) x) ⊆ T) :
    Function.support (fun x : V ↦ (𝓕⁻ (schwartzMul a b)) x) ⊆ S + T := by
  intro z hz
  have hz0 : (𝓕⁻ (schwartzMul a b)) z ≠ 0 := Function.mem_support.mp hz
  rw [fourierInv_schwartzMul] at hz0
  have hz' : z ∈ Function.support
      (MeasureTheory.convolution (fun x : V ↦ (𝓕⁻ a) x) (fun x : V ↦ (𝓕⁻ b) x)
        (mul ℂ ℂ) MeasureTheory.volume) := by
    refine Function.mem_support.mpr ?_
    simpa only [SchwartzMap.convolution_apply] using hz0
  exact Set.add_subset_add ha hb (MeasureTheory.support_convolution_subset (mul ℂ ℂ) hz')
end Auto
