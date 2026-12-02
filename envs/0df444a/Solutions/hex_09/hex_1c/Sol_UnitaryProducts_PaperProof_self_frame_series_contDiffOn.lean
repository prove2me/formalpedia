-- Prove2me | solution 1 for UnitaryProducts.PaperProof.self_frame_series_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:58.948854+00:00
-- url     : https://prove2.me/submissions/3c8e22e2-7624-47b9-874b-ecb989fe8104

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Theorems.hex_00.hex_f4.Thm_UnitaryProducts_PaperProof_general_series_contDiffOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω : ℝ → 𝕄} {w : ℝ}
    (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) := by
  have hcD : ContDiffOn ℝ 1 (derivWithin Ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hcΩ.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  exact general_series_contDiffOn frame_nonnegativeSeries hw hΩ hwidth
    (hcΩ.of_le (by norm_num)) hcD
end UnitaryProducts.PaperProof
