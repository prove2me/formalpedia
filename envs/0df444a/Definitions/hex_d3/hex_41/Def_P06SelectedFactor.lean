-- Prove2me | Definitions.hex_d3.hex_41.Def_P06SelectedFactor
-- name    : P06SelectedFactor
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:00:04.108244+00:00
-- url     : https://prove2.me/theorems/d3419c61-0c15-505e-b4e2-6f980a487a8c
-- title:
--   Polynomial IPS source substitutions over F₂ — definitions
-- statement:
--   Polynomial IPS input, source and evaluation maps over F₂, including source-linear selected-factor substitution.
-- source:
--   P06-07:20261215T054606Z:01, selected-factor direction

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace P06SelectedFactor

abbrev F := ZMod 2
abbrev P (α : Type*) := MvPolynomial α F

noncomputable section

def weak {X S : Type*} : X ⊕ S → P X :=
  Sum.elim MvPolynomial.X (fun _ => 0)

def strong {X S : Type*} (g : S → P X) : X ⊕ S → P X :=
  Sum.elim MvPolynomial.X g

def images {X S T : Type*} (f : S → P (X ⊕ T)) : X ⊕ S → P (X ⊕ T) :=
  Sum.elim (fun x => MvPolynomial.X (.inl x)) f

def selectedFactor {X S T : Type*} (select : S → T) (factor : S → P X)
    (s : S) : P (X ⊕ T) :=
  MvPolynomial.rename Sum.inl (factor s) * MvPolynomial.X (.inr (select s))

end
end P06SelectedFactor


