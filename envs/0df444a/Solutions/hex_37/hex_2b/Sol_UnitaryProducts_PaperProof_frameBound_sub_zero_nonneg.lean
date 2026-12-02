-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameBound_sub_zero_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:43.064404+00:00
-- url     : https://prove2.me/submissions/c21d279f-d04d-4bcd-b6cc-8722417b1690

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_90.hex_17.Thm_UnitaryProducts_PaperProof_frameBound_positive_tail
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    0 ≤ frameBound w - frameBound 0 := by
  rw [← frameBound_positive_tail hw0 hw]
  exact tsum_nonneg (fun n ↦ mul_nonneg (frameCoeff_nonneg _) (pow_nonneg hw0 _))
end UnitaryProducts.PaperProof
