-- Prove2me | Definitions.hex_39.hex_0f.Def_P06C11Result
-- name    : P06C11Result
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:04:58.302284+00:00
-- url     : https://prove2.me/theorems/390fbd60-e820-5ce8-af82-e3aa0f09c729
-- title:
--   Boolean slots and linear lifts over the binary field
-- statement:
--   A formal certificate has two prescribed substitutions. The linear subclass has input-only coefficients. All degrees refer to polynomials before substitution.
-- source:
--   P06, 30 November 2026, Frobenius lift and linear optimality, C11, exact semantic degree statement.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
namespace DifferenceDegree
open MvPolynomial
abbrev K:=ZMod 2
abbrev P (V : Type) := MvPolynomial V K
abbrev Xs (n : Nat) := Fin n
abbrev J (n : Nat) := Sum (Xs n) (Xs n)
variable {n : Nat}
noncomputable section
def Bin (i : Xs n) : P (Xs n) := X i^2+X i
def images (z : Xs n→P (Xs n)) : J n→P (Xs n) := Sum.elim X z
def emb (i : Xs n) : P (J n):=X (.inl i)
def hole (i : Xs n) : P (J n):=X (.inr i)
def isCert (p : P (Xs n)) (H : P (J n)) := aeval (images (fun _=>0)) H=0 ∧ aeval (images Bin) H=p^2+p
def linear (Q : Xs n→P (Xs n)) : P (J n) := ∑i,hole i*aeval emb (Q i)
end
end DifferenceDegree


