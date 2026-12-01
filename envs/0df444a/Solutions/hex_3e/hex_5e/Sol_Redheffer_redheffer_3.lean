-- Prove2me | solution 1 for Redheffer.redheffer_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:33.131711+00:00
-- url     : https://prove2.me/submissions/5b49fe6b-9c94-48f2-84cb-77dac70f934c

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_8d.hex_54.Thm_Redheffer_redheffer_general

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution : (redheffer 3).det = mertens 3 := redheffer_general 2
end Redheffer
