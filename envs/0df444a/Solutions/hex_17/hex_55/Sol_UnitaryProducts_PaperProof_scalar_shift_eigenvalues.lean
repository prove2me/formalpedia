-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalar_shift_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:13:04.661626+00:00
-- url     : https://prove2.me/submissions/e162703e-7305-483d-91d5-d576e219da73

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps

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
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) (b : ℝ)
    (hB : (H - b • (1 : 𝕄)).IsHermitian) :
    Set.range hB.eigenvalues = (fun x : ℝ ↦ x - b) '' Set.range hH.eigenvalues := by
  rw [← hB.spectrum_real_eq_range_eigenvalues, ← hH.spectrum_real_eq_range_eigenvalues,
    ← Set.sub_singleton, spectrum.sub_singleton_eq, Algebra.algebraMap_eq_smul_one]
end UnitaryProducts.PaperProof
