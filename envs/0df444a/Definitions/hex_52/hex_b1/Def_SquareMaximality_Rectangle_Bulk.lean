-- Prove2me | Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
-- name    : SquareMaximality_Rectangle_Bulk
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:12:52.086709+00:00
-- url     : https://prove2.me/theorems/52b14142-b1c1-52a7-b3df-cc44cb493a82
-- title:
--   Bulk
-- statement:
--   Definitions and structural lemmas for Bulk, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Theorems.hex_ce.hex_2e.Thm_SquareMaximality_Rectangle_SharpTrapezoid_sharpTrapezoidFormula
import Theorems.hex_59.hex_f5.Thm_SquareMaximality_Rectangle_Spectral_rectangularSpectralCofactor

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section
noncomputable def grid (a k : ℕ) : ℝ := (k : ℝ) / (a : ℝ)
noncomputable def spectralLower (a : ℕ) : ℝ :=
  Real.log (a : ℝ)⁻¹ +
    ((a - 1 : ℕ) : ℝ) * Real.log ((alpha / 2) / (a : ℝ))
noncomputable def bulkInputs
    (hMatrixTree : RectangleCofactorInput) : Concrete.Inputs kernelIntegral :=
  (((ProductInputs.determinantalInputs hMatrixTree
      (Spectral.rectangularSpectralCofactor hMatrixTree)).toKernelInputs
        SharpTrapezoid.sharpTrapezoidFormula).toConcreteInputs)
end
end SquareMaximality.Rectangle.Bulk


