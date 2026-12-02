-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_bands_principal_logarithm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:45.683704+00:00
-- url     : https://prove2.me/submissions/9cec656d-4054-4c24-843f-cb15c0cbe302

module
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Theorems.hex_ea.hex_fb.Thm_UnitaryProducts_PaperProof_cut_log_eq_principal
public import Theorems.hex_cb.hex_10.Thm_UnitaryProducts_Prose_existsUnique_log_open_turn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : 𝕄) (α : ℝ)
    (hu : star W * W = 1)
    (hcut : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ W) :
    let G := ((α + π : ℝ) : ℂ) • (1 : 𝕄) +
      I • cfc Complex.log (Complex.exp (I * ((α + π : ℝ) : ℂ)) • W)
    ∃ hG : G.IsHermitian,
      (∀ i, hG.eigenvalues i ∈ Ioo α (α + 2 * π)) ∧ evol G 1 = W := by
  obtain ⟨A, ⟨hA, hwin, he⟩, _⟩ := existsUnique_log_open_turn
    ⟨W, Matrix.mem_unitaryGroup_iff'.mpr hu⟩ α hcut
  have hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    rintro x ⟨i, rfl⟩
    exact hwin i
  have hformula := (cut_log_eq_principal hA he hopen).2
  dsimp only
  rw [← hformula]
  exact ⟨hA, hwin, he⟩
end UnitaryProducts.PaperProof
