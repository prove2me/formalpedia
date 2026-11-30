-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.eval_matrixPath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:12.265045+00:00
-- url     : https://prove2.me/submissions/7370d076-1c7e-46ff-85b3-e7ed2174a4ea

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution (A B : Matrix n n Real) (t : Real) :
    (evalRingHom t).mapMatrix (matrixPath A B) = (1 - t) • A + t • B := by
  ext i j
  simp [matrixPath]
  ring
end NRR.FiniteGenericPerturbation
