-- Prove2me | Definitions.hex_01.hex_ea.Def_P06Correction
-- name    : P06Correction
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:43:47.690512+00:00
-- url     : https://prove2.me/theorems/01eaa9cc-49c8-5cd0-8671-7c40e6d18372
-- title:
--   IPS polynomial source substitutions over F₂ — definitions
-- statement:
--   Polynomial input and source variables, their zero and generator evaluations, and simultaneous substitution of old source variables over F₂.
-- source:
--   P06-07:20261215T054606Z:01, conditional generator-correction transport

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace P06Correction

abbrev F := ZMod 2
abbrev P (α : Type*) := MvPolynomial α F

noncomputable section

def weak {X S : Type*} : X ⊕ S → P X :=
  Sum.elim MvPolynomial.X (fun _ => 0)

def strong {X S : Type*} (g : S → P X) : X ⊕ S → P X :=
  Sum.elim MvPolynomial.X g

def images {X S T : Type*} (f : S → P (X ⊕ T)) : X ⊕ S → P (X ⊕ T) :=
  Sum.elim (fun x => MvPolynomial.X (.inl x)) f

end
end P06Correction


