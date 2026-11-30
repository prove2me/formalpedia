-- Prove2me | solution 1 for Lean4LPD.PauliString.highNorm_trotterStepTraj_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:40:28.232+00:00
-- url     : https://prove2.me/submissions/824f125f-52df-4495-b3cc-243fccbe8207

module
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Definitions.hex_d6.hex_65.Def_LeanPool_LowWeightPauliDynamics_Pauli_TrotterTruncate
public import Theorems.hex_02.hex_38.Thm_Lean4LPD_PauliString_trotterStepTraj_succ
public import Theorems.hex_b0.hex_bc.Thm_Lean4LPD_PauliString_highNorm_truncOp_compl


set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
open Finset
variable {n : ℕ}
namespace Lean4LPD.PauliString
theorem _root_.solution (Gs : ℕ → PauliString n) (θ : ℕ → ℝ)
    (period wstar : ℕ) (O : Matrix (Bits n) (Bits n) ℂ) (d : ℕ) :
    highNorm wstar (trotterStepTraj Gs θ period wstar O (d + 1)) = 0 := by
  rw [trotterStepTraj_succ, highNorm_truncOp_compl]
end Lean4LPD.PauliString
