-- Prove2me | Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
-- name    : PeterfalviProblem_Algebra_FrobeniusCyclicModule
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:30:17.001992+00:00
-- url     : https://prove2.me/theorems/08066a99-56f9-44aa-998e-ef9f7ca5e759
-- title:
--   Frobenius Cyclic Module
-- statement:
--   Definitions and structural lemmas for Frobenius Cyclic Module, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
set_option autoImplicit false
namespace PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
noncomputable def frobEnd : Module.End (ZMod p) (GaloisField p q) :=
  (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p q)).toLinearMap
end PeterfalviProblem


