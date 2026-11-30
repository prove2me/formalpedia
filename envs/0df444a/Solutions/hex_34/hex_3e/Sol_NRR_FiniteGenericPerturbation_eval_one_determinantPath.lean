-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.eval_one_determinantPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:06.317792+00:00
-- url     : https://prove2.me/submissions/9d4f4959-e58a-4a8e-881d-6e4a7840e2e7

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_65.hex_5e.Thm_NRR_FiniteGenericPerturbation_eval_determinantPath

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution (A B : Matrix n n Real) :
    eval 1 (determinantPath A B) = Matrix.det B := by
  rw [eval_determinantPath]
  simp
end NRR.FiniteGenericPerturbation
