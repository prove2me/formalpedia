-- Prove2me | solution 2 for ParallelPostulate.HyperbolicPlane.mem_plane
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:03.188149+00:00
-- url     : https://prove2.me/submissions/85d108cf-9454-4c54-91bb-a274a025b5ff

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
open ParallelPostulate.HyperbolicPlane
open Pairs
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
omit [IsStrictOrderedRing K]
theorem solution {κ : K} {p : K × K} : p ∈ plane κ ↔ 0 < 1 + κ * (p.1 ^ 2 + p.2 ^ 2) := by 
  exact Iff.rfl
