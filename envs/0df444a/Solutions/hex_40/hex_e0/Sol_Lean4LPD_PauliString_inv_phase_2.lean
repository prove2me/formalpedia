-- Prove2me | solution 2 for Lean4LPD.PauliString.inv_phase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:17.389489+00:00
-- url     : https://prove2.me/submissions/6935314b-2ad4-437a-8150-c6cff9ae8d27

module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
theorem solution (s : PauliString n) :
    s⁻¹.phase = -s.phase + signPhase (s.z ⬝ᵥ s.x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
