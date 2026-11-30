-- Prove2me | solution 1 for PeterfalviProblem.minpoly_frobEnd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:41.525855+00:00
-- url     : https://prove2.me/submissions/3c5a26c7-0087-4677-b925-917425ae2059

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) :
    minpoly (ZMod p) (frobEnd p q) = X ^ q - 1 := by
  have h := FiniteField.minpoly_frobeniusAlgHom (ZMod p) (GaloisField p q)
  rwa [GaloisField.finrank p hq0] at h
end PeterfalviProblem
