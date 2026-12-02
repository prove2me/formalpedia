-- Prove2me | solution 1 for KKPSpectral.BN.exists_card_one_writing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:58.161594+00:00
-- url     : https://prove2.me/submissions/f8bcce0c-c1a6-4970-a8d7-f9dfc81dcf15

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_77.hex_28.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct_self
public import Theorems.hex_79.hex_78.Thm_KKPSpectral_BN_isHermitian_eq_sum_smul_vecMulVec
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
theorem _root_.solution (hn : Fintype.card n = 1) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) :
    ∃ (u : n → ℝ) (α : ℝ),
      0 ≤ α ∧ u ⬝ᵥ u = 1 ∧ X = α • vecMulVec u u := by
  haveI : Nonempty n := Fintype.card_pos_iff.mp (by rw [hn]; norm_num)
  let hA := hX.isHermitian
  let i0 : n := Classical.arbitrary n
  let u : n → ℝ := hA.eigenvectorBasis i0
  let α := hA.eigenvalues i0
  have huniq : ∀ k : n, k = i0 := fun k ↦
    Fintype.card_le_one_iff.mp (by rw [hn]) k i0
  refine ⟨u, α, hX.eigenvalues_nonneg i0, eigenvectorBasis_dotProduct_self hA i0, ?_⟩
  have hx :
      X = ∑ k, hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : n → ℝ)
          (hA.eigenvectorBasis k : n → ℝ) := by
    simpa [IsHermitian.eigenvectorUnitary_col_eq] using
      isHermitian_eq_sum_smul_vecMulVec hA
  rw [hx, Fintype.sum_eq_single i0]
  intro k hk
  exact absurd (huniq k) hk
end BN
