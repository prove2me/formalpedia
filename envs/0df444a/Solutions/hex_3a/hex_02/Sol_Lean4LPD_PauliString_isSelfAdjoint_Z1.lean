-- Prove2me | solution 1 for Lean4LPD.PauliString.isSelfAdjoint_Z1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:13:02.752705+00:00
-- url     : https://prove2.me/submissions/0799be5d-ebaa-40c0-89d8-a8cf7180031e

module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
public import Theorems.hex_24.hex_6a.Thm_Lean4LPD_PauliString_isSelfAdjoint_iff_phase

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}
namespace Lean4LPD.PauliString
theorem _root_.solution : IsSelfAdjoint Z1 := isSelfAdjoint_iff_phase.2 (by decide)
end Lean4LPD.PauliString
