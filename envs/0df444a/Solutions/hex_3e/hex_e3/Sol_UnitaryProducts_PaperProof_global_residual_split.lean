-- Prove2me | solution 1 for UnitaryProducts.PaperProof.global_residual_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:59.73844+00:00
-- url     : https://prove2.me/submissions/aa8303a4-c545-4aee-b07f-c39426317e54

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Theorems.hex_df.hex_7f.Thm_UnitaryProducts_Prose_local_residual_at_sample


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (K G L Y Yd : 𝕄) :
    K - G - Yd - I • (K * Y - Y * G) =
      (L - Yd - I • (G * Y - Y * G)) + (K - G - L) -
        I • ((K - G) * Y) := by
  rw [Prose.local_residual_at_sample]
  abel
end UnitaryProducts.PaperProof
