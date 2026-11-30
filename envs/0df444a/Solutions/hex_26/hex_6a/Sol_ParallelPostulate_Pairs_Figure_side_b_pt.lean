-- Prove2me | solution 1 for ParallelPostulate.Pairs.Figure.side_b_pt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T18:04:38.365497+00:00
-- url     : https://prove2.me/submissions/59f7dc7f-d040-4d41-a09c-27237d30a9a6

module
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_dd.hex_95.Def_LeanPool_ParallelPostulate_Geometry

set_option autoImplicit true
@[expose] public section
public section
open ParallelPostulate
open ParallelPostulate.Pairs
variable {K : Type*} [CommRing K]
open ParallelPostulate.Pairs.Figure
namespace ParallelPostulate.Pairs.Figure
theorem _root_.solution (F : Figure K) (t : K) :
    F.a.side (F.b.pt t) = t * cross F.a.dir F.b.dir := by
  simp only [Dim.side, Dim.dir, Dim.pt, cross, ← F.a0_eq_b0]
  ring
end ParallelPostulate.Pairs.Figure
