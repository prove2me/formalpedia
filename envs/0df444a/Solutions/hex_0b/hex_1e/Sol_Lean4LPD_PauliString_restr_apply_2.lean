-- Prove2me | solution 2 for Lean4LPD.PauliString.restr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:58.609384+00:00
-- url     : https://prove2.me/submissions/e5a5a293-869c-424c-a699-f0f833ea145a

module
public import Definitions.hex_1c.hex_16.Def_LeanPool_LowWeightPauliDynamics_Pauli_Trace
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.hex_dd.hex_ab.Def_LeanPool_LowWeightPauliDynamics_Pauli_Coeff
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
open Lean4LPD.PauliString
variable {n : ℕ}
theorem solution (S : Finset (PauliIndex n)) (y : EuclideanSpace ℂ (PauliIndex n))
    (p : PauliIndex n) : (restr S y).ofLp p = if p ∈ S then y.ofLp p else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold restr; try unfold ofLp; try unfold y.ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
