-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalar_shift_sample_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:51.711893+00:00
-- url     : https://prove2.me/submissions/58450390-d431-4ae6-8494-1482fce9a020

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_17.hex_55.Thm_UnitaryProducts_PaperProof_scalar_shift_eigenvalues
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian)
    {w : ℝ} (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) (b : ℝ) :
    ∃ hB : (H - b • (1 : 𝕄)).IsHermitian,
      ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w := by
  have hB := hH.sub (Separation.isHermitian_real_smul
    (show (1 : 𝕄).IsHermitian from Matrix.isHermitian_one) b)
  have hr := scalar_shift_eigenvalues hH b hB
  refine ⟨hB, fun p q ↦ ?_⟩
  have hp : hB.eigenvalues p ∈ (fun x : ℝ ↦ x - b) '' Set.range hH.eigenvalues :=
    hr ▸ Set.mem_range_self p
  have hq : hB.eigenvalues q ∈ (fun x : ℝ ↦ x - b) '' Set.range hH.eigenvalues :=
    hr ▸ Set.mem_range_self q
  obtain ⟨x, ⟨i, rfl⟩, hi⟩ := hp
  obtain ⟨y, ⟨j, rfl⟩, hj⟩ := hq
  rw [← hi, ← hj, sub_sub_sub_cancel_right]
  exact hwidth i j
end UnitaryProducts.PaperProof
