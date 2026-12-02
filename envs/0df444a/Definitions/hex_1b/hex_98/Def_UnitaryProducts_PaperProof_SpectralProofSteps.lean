-- Prove2me | Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
-- name    : UnitaryProducts_PaperProof_SpectralProofSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:20:49.233432+00:00
-- url     : https://prove2.me/theorems/1b98897e-c839-58e3-ba35-8f39a05857b0
-- title:
--   Spectral Proof Steps
-- statement:
--   Definitions and structural lemmas for Spectral Proof Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpectralProofSteps.lean

module
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Prose
noncomputable section
namespace UnitaryProducts.PaperProof
end UnitaryProducts.PaperProof


