-- Prove2me | solution 2 for Potential.endpoint_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:24:29.935461+00:00
-- url     : https://prove2.me/submissions/f4fae3fd-19cf-4505-90d6-c204a93ca830

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Definitions.hex_88.hex_02.Def_MondererShapley_Solution
set_option autoImplicit true
@[expose] public section
public section
open Potential
theorem solution {I : Type*} {A : I → Type*} [DecidableEq I]
    (s : Profile A) (m : Move A) (ms : List (Move A)) :
    endpoint s (m :: ms) = endpoint (Function.update s m.1 m.2) ms := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
