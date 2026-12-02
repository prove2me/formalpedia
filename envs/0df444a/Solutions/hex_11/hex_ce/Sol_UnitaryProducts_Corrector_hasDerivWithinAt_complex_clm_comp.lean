-- Prove2me | solution 1 for UnitaryProducts.Corrector.hasDerivWithinAt_complex_clm_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:41.415903+00:00
-- url     : https://prove2.me/submissions/556d62ae-e1b0-4ab9-8dd8-8bd559976b57

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.Corrector
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace UnitaryProducts.Corrector
theorem _root_.solution (L : E →L[ℂ] F)
    {v : ℝ → E} {vd : E} {S : Set ℝ} {s : ℝ}
    (hv : HasDerivWithinAt v vd S s) :
    HasDerivWithinAt (fun t ↦ L (v t)) (L vd) S s :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hv
end UnitaryProducts.Corrector
