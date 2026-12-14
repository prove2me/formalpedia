-- Prove2me | solution 2 for Lean4LPD.PauliString.site_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:48.34589+00:00
-- url     : https://prove2.me/submissions/1e3ad258-60c4-4f2d-94cd-6e0101d2c91d

module
public import Mathlib.Data.Fin.VecNotation
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
public import Definitions.hex_3f.hex_9d.Def_LeanPool_LowWeightPauliDynamics_Pauli_Weight
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {G s t : PauliString n} {i : Fin n}
theorem solution (s t : PauliString n) (i : Fin n) :
    site (s * t) i = site s i + site t i := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold site; first | rfl | omega | ring | norm_num | simp_all | grind)
