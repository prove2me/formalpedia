-- Prove2me | solution 1 for KKPSpectral.BN.inner_self_rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:48.964122+00:00
-- url     : https://prove2.me/submissions/11efe8bb-fd52-4c02-9e83-9c6d6808790c

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_15.hex_6b.Thm_KKPSpectral_BN_inner_vecMulVec_vecMulVec
public import Theorems.hex_1f.hex_ef.Thm_KKPSpectral_BN_inner_add_left
public import Theorems.hex_21.hex_6b.Thm_KKPSpectral_BN_inner_add_right
public import Theorems.hex_91.hex_89.Thm_KKPSpectral_BN_inner_smul_left
public import Theorems.hex_44.hex_de.Thm_KKPSpectral_BN_inner_smul_right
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
theorem _root_.solution {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) (α β : ℝ) :
    inner (α • vecMulVec u u + β • vecMulVec v v)
        (α • vecMulVec u u + β • vecMulVec v v) =
      α ^ 2 + β ^ 2 := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  simp [inner_vecMulVec_vecMulVec, hu, hv, huv, hvu]
  ring
end BN
