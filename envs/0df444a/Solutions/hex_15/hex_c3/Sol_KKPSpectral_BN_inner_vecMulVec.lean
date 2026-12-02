-- Prove2me | solution 1 for KKPSpectral.BN.inner_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:58:34.377479+00:00
-- url     : https://prove2.me/submissions/8382abe0-4cc2-4f3d-a6b7-daf8ce798932

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_06.hex_e8.Thm_KKPSpectral_BN_inner_eq_sum
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (vecMulVec u u) = u ⬝ᵥ C *ᵥ u := by
  rw [inner_eq_sum]
  simp_rw [vecMulVec_apply]
  have h : ∑ i, ∑ j, C i j * (u i * u j) = ∑ i, u i * ∑ j, C i j * u j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ j, C i j * (u i * u j) = ∑ j, u i * (C i j * u j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = u i * ∑ j, C i j * u j := (Finset.mul_sum _ _ _).symm
  rw [h]
  simp [dotProduct, mulVec]
end BN
