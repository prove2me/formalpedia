-- Prove2me | solution 1 for Auto.aux_hKernelGaussianMultiset_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:48.481377+00:00
-- url     : https://prove2.me/submissions/50798643-e096-4671-8500-b65320d792be

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4c.hex_b8.Thm_Auto_aux_hKernelShiftedScale_mem_sequenceDistanceBall
public import Theorems.hex_58.hex_98.Thm_Auto_aux_hKernelMaxScale_mem_sequenceDistanceBall

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) :
    aux_ValidKernelGaussianPackage γ i (aux_hKernelGaussianMultiset γ i) := by
  classical
  have hpair (t₀ t₁ : ℤ → ℝ) (u : Fin 2)
      (ht₀ : t₀ ∈ sequenceDistanceBall (γ.scales i 1) (geometricDelta γ))
      (ht₁ : t₁ ∈ sequenceDistanceBall (γ.scales i 1) (geometricDelta γ)) :
      (aux_sequencePairOf t₀ t₁, u).1 0 ∈
          sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) ∧
        (aux_sequencePairOf t₀ t₁, u).1 1 ∈
          sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) := by
    constructor
    · simpa [aux_sequencePairOf] using ht₀
    · simpa [aux_sequencePairOf] using ht₁
  unfold aux_ValidKernelGaussianPackage
  intro q hq
  by_cases horientation : γ.orientation i = 0
  · simp only [aux_hKernelGaussianMultiset, if_pos horientation,
      Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact hpair _ _ _
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 0)
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 0)
    · exact hpair _ _ _
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 0)
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 1)
    · exact hpair _ _ _
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 1)
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 0)
    · exact hpair _ _ _
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 1)
        (aux_hKernelMaxScale_mem_sequenceDistanceBall γ i 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 0)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 0)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
  · simp only [aux_hKernelGaussianMultiset, if_neg horientation,
      Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 0)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 0 1)
    · exact hpair _ _ _
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 0)
        (aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i 1 1)
end Auto
