-- Prove2me | solution 1 for SquareMaximality.Rectangle.Bulk.log_tauRect_square_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:15:21.791491+00:00
-- url     : https://prove2.me/submissions/6a79e632-dba6-465c-a008-022faa6aa273

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Theorems.hex_a5.hex_3e.Thm_SquareMaximality_Rectangle_Product_log_rectangularSpectralProduct
import Theorems.hex_59.hex_f5.Thm_SquareMaximality_Rectangle_Spectral_rectangularSpectralCofactor


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section
namespace SquareMaximality.Rectangle.Bulk
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput) (n : ℕ) :
    Real.log (tauRect (n + 1) (n + 1) : ℝ) /
        (((n + 1 : ℕ) : ℝ) ^ 2) =
      spectralBase (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) +
      C (n + 1) / ((n + 1 : ℕ) : ℝ) +
      residualPotential (n + 1) (n + 1) /
        (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have ha : 0 < n + 1 := by omega
  have hlog : Real.log (tauRect (n + 1) (n + 1) : ℝ) =
      Concrete.logProduct spectralBase (n + 1) (n + 1) := by
    calc
      Real.log (tauRect (n + 1) (n + 1) : ℝ) =
          Real.log (rectangularSpectralProduct (n + 1) (n + 1)) :=
        ProductInputs.log_tauRect_eq_spectral hMatrixTree
          (Spectral.rectangularSpectralCofactor hMatrixTree) ha ha
      _ = Concrete.logProduct spectralBase (n + 1) (n + 1) :=
        log_rectangularSpectralProduct ha ha
  rw [hlog, Concrete.logProduct]
  have hcast : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp
end SquareMaximality.Rectangle.Bulk
