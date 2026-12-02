-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_entry_ansatz_verified
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:55.717773+00:00
-- url     : https://prove2.me/submissions/2a34273d-fff7-4991-bb8f-0d247452d8ca

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_8b.hex_00.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_derivative
public import Theorems.hex_a7.hex_b6.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_endpoints

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) (a : ℂ) :
    (∀ τ : ℝ, HasDerivAt (fun t ↦ closedCellMultiplier t x * a)
      ((τ : ℂ) * a - I * x * (closedCellMultiplier τ x * a)) τ) ∧
    closedCellMultiplier (-1 / 2) x * a = (frameMult x : ℂ) * a ∧
    closedCellMultiplier (1 / 2) x * a = (frameMult x : ℂ) * a := by
  refine ⟨?_, congrArg (· * a) (closedCellMultiplier_endpoints hx).2,
    congrArg (· * a) (closedCellMultiplier_endpoints hx).1⟩
  intro τ
  refine ((closedCellMultiplier_derivative x τ).mul_const a).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  ring
end UnitaryProducts.PaperProof
