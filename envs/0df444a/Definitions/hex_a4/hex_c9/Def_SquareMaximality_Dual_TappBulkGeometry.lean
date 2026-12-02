-- Prove2me | Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
-- name    : SquareMaximality_Dual_TappBulkGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:19:40.41594+00:00
-- url     : https://prove2.me/theorems/a4c900ec-5989-5740-94fa-12884bad4aca
-- title:
--   Tapp Bulk Geometry
-- statement:
--   Definitions and structural lemmas for Tapp Bulk Geometry, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_ff.hex_4a.Thm_SquareMaximality_Dual_finPoint_injective

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
def squareGrid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (rectanglePrimal n n).toSimpleGraph
def squareGridCoord (n : ℕ) :
    (Fin n × Fin n) ↪ Boundary.LatticePoint where
  toFun := finPoint
  inj' := finPoint_injective
noncomputable def squareGridIndex {n : ℕ} (p : Fin n × Fin n) : ℕ :=
  ((wordsOnPageOrderIso (squareGridCoord n)).toEquiv.symm p).1
theorem squareGridIndex_lt {n : ℕ} (p : Fin n × Fin n) :
    squareGridIndex p < Fintype.card (Fin n × Fin n) :=
  ((wordsOnPageOrderIso (squareGridCoord n)).toEquiv.symm p).2
abbrev SquareScanShift (n X Y : ℕ) :=
  Fin (n - X + 1) × Fin (n - Y + 1)
def squareScanCurrent
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    Fin n × Fin n :=
  (⟨z.1 + 1 + d.1.1, by omega⟩, ⟨z.2 + d.2.1, by omega⟩)
noncomputable def squareScanIndex
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) : ℕ :=
  squareGridIndex (squareScanCurrent z hx hy hX hY d)
noncomputable def squareScanIndices
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) : Finset ℕ := by
  classical
  exact Finset.univ.image (squareScanIndex z hx hy hX hY)
def squareStepSW {n : ℕ} (p : Fin n × Fin n) (hx : 0 < p.1.1) :
    Fin n × Fin n :=
  (⟨p.1.1 - 1, by omega⟩, p.2)
def squareStepNW {n : ℕ} (p : Fin n × Fin n)
    (hx : 0 < p.1.1) (hy : p.2.1 + 1 < n) : Fin n × Fin n :=
  (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 + 1, hy⟩)
def squareStepNE {n : ℕ} (p : Fin n × Fin n)
    (hy : p.2.1 + 1 < n) : Fin n × Fin n :=
  (p.1, ⟨p.2.1 + 1, hy⟩)
end Dual
end SquareMaximality


