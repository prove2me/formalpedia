-- Prove2me | solution 1 for KKPSpectral.BN.inner_rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:48.463303+00:00
-- url     : https://prove2.me/submissions/19992e4c-4a13-48f7-8bfe-af9bd6805eb2

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_c3.hex_49.Thm_KKPSpectral_BN_inner_smul_vecMulVec
public import Theorems.hex_21.hex_6b.Thm_KKPSpectral_BN_inner_add_right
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
theorem _root_.solution (C : Matrix n n ℝ) (u v : n → ℝ) (α β : ℝ) :
    inner C (α • vecMulVec u u + β • vecMulVec v v) =
      α * (u ⬝ᵥ C *ᵥ u) + β * (v ⬝ᵥ C *ᵥ v) := by
  simp [inner_add_right, inner_smul_vecMulVec]
end BN
