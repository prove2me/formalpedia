-- Prove2me | Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
-- name    : SquareMaximality_Dual_Rectangle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:18:19.37159+00:00
-- url     : https://prove2.me/theorems/591556d1-788c-55fd-891d-3f007733daf6
-- title:
--   Rectangle
-- statement:
--   Definitions and structural lemmas for Rectangle, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
abbrev BoundedFace (r s : ℕ) := Fin (r - 1) × Fin (s - 1)
abbrev RectangleDualVertex (r s : ℕ) := Option (BoundedFace r s)
structure HorizontalEdge (r s : ℕ) where
  x : Fin (r - 1)
  y : Fin s
deriving DecidableEq
def horizontalEdgeEquiv (r s : ℕ) :
    (Fin (r - 1) × Fin s) ≃ HorizontalEdge r s where
  toFun e := ⟨e.1, e.2⟩
  invFun e := (e.x, e.y)
  left_inv _ := rfl
  right_inv _ := rfl
instance (r s : ℕ) : Fintype (HorizontalEdge r s) :=
  Fintype.ofEquiv (Fin (r - 1) × Fin s) (horizontalEdgeEquiv r s)
structure VerticalEdge (r s : ℕ) where
  x : Fin r
  y : Fin (s - 1)
deriving DecidableEq
def verticalEdgeEquiv (r s : ℕ) :
    (Fin r × Fin (s - 1)) ≃ VerticalEdge r s where
  toFun e := ⟨e.1, e.2⟩
  invFun e := (e.x, e.y)
  left_inv _ := rfl
  right_inv _ := rfl
instance (r s : ℕ) : Fintype (VerticalEdge r s) :=
  Fintype.ofEquiv (Fin r × Fin (s - 1)) (verticalEdgeEquiv r s)
inductive RectangleEdge (r s : ℕ)
  | horizontal : HorizontalEdge r s → RectangleEdge r s
  | vertical : VerticalEdge r s → RectangleEdge r s
deriving DecidableEq
def rectangleEdgeEquiv (r s : ℕ) :
    HorizontalEdge r s ⊕ VerticalEdge r s ≃ RectangleEdge r s where
  toFun
    | .inl e => .horizontal e
    | .inr e => .vertical e
  invFun
    | .horizontal e => .inl e
    | .vertical e => .inr e
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl
instance (r s : ℕ) : Fintype (RectangleEdge r s) :=
  Fintype.ofEquiv (HorizontalEdge r s ⊕ VerticalEdge r s) (rectangleEdgeEquiv r s)
def horizontalPrimalLeft {r s : ℕ} (e : HorizontalEdge r s) : Fin r × Fin s :=
  (⟨e.x.1, by have := e.x.2; omega⟩, e.y)
def horizontalPrimalRight {r s : ℕ} (e : HorizontalEdge r s) : Fin r × Fin s :=
  (⟨e.x.1 + 1, by have := e.x.2; omega⟩, e.y)
def verticalPrimalBottom {r s : ℕ} (e : VerticalEdge r s) : Fin r × Fin s :=
  (e.x, ⟨e.y.1, by have := e.y.2; omega⟩)
def verticalPrimalTop {r s : ℕ} (e : VerticalEdge r s) : Fin r × Fin s :=
  (e.x, ⟨e.y.1 + 1, by have := e.y.2; omega⟩)
def rectanglePrimal (r s : ℕ) :
    LabeledMultigraph (Fin r × Fin s) (RectangleEdge r s) where
  ends
    | .horizontal e => s(horizontalPrimalLeft e, horizontalPrimalRight e)
    | .vertical e => s(verticalPrimalBottom e, verticalPrimalTop e)
def horizontalBelow {r s : ℕ} (e : HorizontalEdge r s) : RectangleDualVertex r s :=
  if hy : e.y.1 = 0 then none
  else some (e.x, ⟨e.y.1 - 1, by
    have hypos : 0 < e.y.1 := Nat.pos_of_ne_zero hy
    have hys := e.y.2
    omega⟩)
def horizontalAbove {r s : ℕ} (e : HorizontalEdge r s) : RectangleDualVertex r s :=
  if hy : e.y.1 + 1 < s then
    some (e.x, ⟨e.y.1, by omega⟩)
  else none
def verticalLeft {r s : ℕ} (e : VerticalEdge r s) : RectangleDualVertex r s :=
  if hx : e.x.1 = 0 then none
  else some (⟨e.x.1 - 1, by
    have hxpos : 0 < e.x.1 := Nat.pos_of_ne_zero hx
    have hxr := e.x.2
    omega⟩, e.y)
def verticalRight {r s : ℕ} (e : VerticalEdge r s) : RectangleDualVertex r s :=
  if hx : e.x.1 + 1 < r then
    some (⟨e.x.1, by omega⟩, e.y)
  else none
def rectangleDual (r s : ℕ) :
    LabeledMultigraph (RectangleDualVertex r s) (RectangleEdge r s) where
  ends
    | .horizontal e => s(horizontalBelow e, horizontalAbove e)
    | .vertical e => s(verticalLeft e, verticalRight e)
def bottomFace {r s : ℕ} (hs : 2 ≤ s) (x : Fin (r - 1)) : BoundedFace r s :=
  (x, ⟨0, by omega⟩)
def boundedFaceAt {r s : ℕ} (x : Fin (r - 1)) (y : ℕ) (hy : y < s - 1) :
    BoundedFace r s :=
  (x, ⟨y, hy⟩)
end Dual
end SquareMaximality


