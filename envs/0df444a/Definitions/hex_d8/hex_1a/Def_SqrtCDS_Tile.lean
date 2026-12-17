-- Prove2me | Definitions.hex_d8.hex_1a.Def_SqrtCDS_Tile
-- name    : SqrtCDS_Tile
-- status  : Definition
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:20.601694+00:00
-- url     : https://prove2.me/theorems/d81ad411-9667-5adf-aa8c-02bb9f954691
-- title:
--   The six sites of a Walsh tensor
-- statement:
--   Four corner registers carry the bit strings entering the Walsh signs. Two more sites carry auxiliary registers. These definitions specify the ideal tensor, the two wire directions and the obstruction applied to this arrangement.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Quantum/GeometryTile.lean#L10-L10

import Definitions.hex_c8.hex_3b.Def_SqrtCDS_Layouts
import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic
import Mathlib.Topology.Algebra.MvPolynomial

-- Quantum/GeometryTile.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS.Geometry

noncomputable section

abbrev Tile (m q : ℕ) := ((Word m × Word m) × (Word m × Word m)) × (Word q × Word q)

def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

def tile (m q : ℕ) (w b : ℝ) : Layout Plane (Tile m q) :=
  ((Layout.wire (pt (-w/2) (1/2)) (pt (w/2) (1/2)) (Word m)).prod
    (Layout.wire (pt (-w/2) (-1/2)) (pt (w/2) (-1/2)) (Word m))).prod
    (Layout.wire (pt 0 (b/2)) (pt 0 (-b/2)) (Word q))

def ideal (m q : ℕ) : Tile m q → ℂ :=
  fun (((x,y),(x',y')),(i,j)) => if x = x' ∧ y = y' ∧ i = j then (walsh x y : ℂ) else 0

def TileObstruction : Prop :=
  ∀ {m q : ℕ} {w b : ℝ}, 0 < w → w ≤ 1 → 2 ≤ b → 10000*b ≤ (m : ℝ)*w^2 →
    ∀ {Z : Tile m q → ℂ}, TP (tile m q w b) Z (2*m+b*q+(m:ℝ)*w^2/20) →
      Robust.energy (ideal m q - Z) ≤ (((2:ℝ)^32)⁻¹)^2 * Robust.energy (ideal m q) → False

end
end Geometry
end QuantumCDS
end


