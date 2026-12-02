-- Prove2me | Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
-- name    : UnitaryProducts_Corrector_SeparatedFrameKernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:07:03.233707+00:00
-- url     : https://prove2.me/theorems/249d0d4f-c695-5f2d-ab16-bd4a62d4454d
-- title:
--   Separated Frame Kernel
-- statement:
--   Definitions and structural lemmas for Separated Frame Kernel, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameKernel.lean

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
namespace UnitaryProducts.Separation
end UnitaryProducts.Separation


