-- Prove2me | Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
-- name    : SquareMaximality_ClosedWalk_PlaneReflection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:30:06.264472+00:00
-- url     : https://prove2.me/theorems/5b4b84a2-3ab6-5b29-8660-a779979a0e24
-- title:
--   Plane Reflection
-- statement:
--   Definitions and structural lemmas for Plane Reflection, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def reflectXStep : Step → Step
  | .east => .west
  | .west => .east
  | .north => .north
  | .south => .south
def reflectXAt {n : ℕ} (σ : ℕ) (ω : Word n) : Word n :=
  fun i => if i.1 < σ then ω i else reflectXStep (ω i)
def xUpperTimes {n : ℕ} (ω : Word n) (k : ℤ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun t => k ≤ (position ω t).1
end ClosedWalk
end SquareMaximality


