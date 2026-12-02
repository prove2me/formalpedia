-- Prove2me | Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
-- name    : SquareMaximality_Dual_TappBulk
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:13:17.221517+00:00
-- url     : https://prove2.me/theorems/9f6017ae-e1c6-5e67-935d-d194f32f3088
-- title:
--   Tapp Bulk
-- statement:
--   Definitions and structural lemmas for Tapp Bulk, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Theorems.hex_99.hex_44.Thm_SquareMaximality_Dual_squareGrid_containsUnitSquare

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Filter
open scoped Topology BigOperators
noncomputable section
def SquarePrefixMultiplierUpperBound (B : ℝ) : Prop :=
  ∀ (n k : ℕ), k < Fintype.card (Fin n × Fin n) →
    wordsPrefixMultiplier (squareGrid n) (squareGridCoord n) k ≤ B
def SquareScanMultiplierUpperBound
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y),
    wordsPrefixMultiplier (squareGrid n) (squareGridCoord n)
      (squareScanIndex z hx hy hX hY d) ≤ M
def SquareBoundaryPrefixMultiplierOne : Prop :=
  ∀ (n k : ℕ) (hk : k < Fintype.card (Fin n × Fin n)),
    let p := (wordsOnPageOrderIso (squareGridCoord n)).toEquiv ⟨k, hk⟩
    p.1.1 = 0 ∨ p.2.1 + 1 = n →
      wordsPrefixMultiplier (squareGrid n) (squareGridCoord n) k = 1
def SquareCompleteStepResistanceUpperBound : Prop :=
  ∀ (n k : ℕ) (hk : k < Fintype.card (Fin n × Fin n)),
    let p := (wordsOnPageOrderIso (squareGridCoord n)).toEquiv ⟨k, hk⟩
    ∀ (hpx : 0 < p.1.1) (hpy : p.2.1 + 1 < n),
      let hsquare := squareGrid_containsUnitSquare p hpx hpy
      twoForestResistance (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k)
        (unitSquareSWVertex hsquare) (unitSquareNECornerVertex hsquare) ≤ 2
def bulkSide (X Y n : ℕ) : ℕ := n + (X + Y + 1)
end
end Dual
end SquareMaximality


