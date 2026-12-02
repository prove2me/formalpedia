-- Prove2me | Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
-- name    : SquareMaximality_Rectangle_ProductInputs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:08:56.342992+00:00
-- url     : https://prove2.me/theorems/6ef1a9b8-b4a2-5307-81b1-2871a97c409a
-- title:
--   Product Inputs
-- statement:
--   Definitions and structural lemmas for Product Inputs, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/ProductInputs.lean

import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Theorems.hex_d2.hex_20.Thm_SquareMaximality_Rectangle_Product_fullSpectralTreeProduct_eq
import Theorems.hex_a5.hex_3e.Thm_SquareMaximality_Rectangle_Product_log_rectangularSpectralProduct

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.ProductInputs
open Product
noncomputable section
def cornerRoot (a t : ℕ) (ha : 0 < a) (ht : 0 < t) : Fin a × Fin t :=
  (⟨0, ha⟩, ⟨0, ht⟩)
def RectangularSpectralCofactorInput : Prop :=
  ∀ (a t : ℕ) (ha : 0 < a) (ht : 0 < t),
    ((Matrix.det
      (rectangleReducedLapMatrix a t (cornerRoot a t ha ht)) : ℤ) : ℝ) =
      fullSpectralTreeProduct a t
theorem log_tauRect_eq_spectral
    (hMatrixTree : RectangleCofactorInput)
    (hSpectral : RectangularSpectralCofactorInput)
    {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Real.log (tauRect a t : ℝ) =
      Real.log (rectangularSpectralProduct a t) := by
  let root := cornerRoot a t ha ht
  have hcofactor := hMatrixTree a t ha ht root
  have hcast : (tauRect a t : ℝ) =
      ((Matrix.det (rectangleReducedLapMatrix a t root) : ℤ) : ℝ) := by
    exact_mod_cast hcofactor
  rw [hcast]
  change Real.log
      ((Matrix.det (rectangleReducedLapMatrix a t
        (cornerRoot a t ha ht)) : ℤ) : ℝ) = _
  rw [hSpectral a t ha ht, fullSpectralTreeProduct_eq ha ht]
noncomputable def determinantalInputs
    (hMatrixTree : RectangleCofactorInput)
    (hSpectral : RectangularSpectralCofactorInput) :
    Trapezoid.DeterminantalInputs where
  logDeterminant a t := Real.log (rectangularSpectralProduct a t)
  base := spectralBase
  matrixTreeLog := fun ha ht =>
    log_tauRect_eq_spectral hMatrixTree hSpectral ha ht
  rectangularProductLog := fun ha ht =>
    log_rectangularSpectralProduct ha ht
end
end SquareMaximality.Rectangle.ProductInputs


