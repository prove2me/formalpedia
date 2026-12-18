-- Prove2me | Definitions.hex_ba.hex_cb.Def_P06_CartesianSlotSeparation
-- name    : P06_CartesianSlotSeparation
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T11:16:00.627003+00:00
-- url     : https://prove2.me/theorems/bacb3375-afa1-5b9a-9298-a4079364dffa
-- title:
--   Thirteen-slot Boolean Cartesian-CNF source model
-- statement:
--   The ordinary MvPolynomial Bool source model over four original variables and thirteen native slots. It separates four original-variable coordinates from thirteen source slots; among the slots, indices 0–8 are Cartesian clause slots and 9–12 are Boolean-axiom slots.
-- source:
--   P06-11:20261217T082818Z:01 and P06-11:20261217T080818Z:01 research records. No novelty claim. Distinct from P06RepairSeparation.linear_and_unrestricted_optimal_dags, whose target is Boolean repair of ∏xᵢ² + ∏xᵢ.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Ring.BooleanRing

open MvPolynomial

abbrev SlotVar := Fin 4 ⊕ Fin 13
abbrev SlotExp := SlotVar →₀ ℕ

noncomputable def xPart (d : SlotExp) : Fin 4 →₀ ℕ :=
  d.comapDomain Sum.inl (by
    intro a ha b hb h
    exact Sum.inl.inj h)

noncomputable def slotPart (d : SlotExp) : Fin 13 →₀ ℕ :=
  d.comapDomain Sum.inr (by
    intro a ha b hb h
    exact Sum.inr.inj h)

noncomputable def dropSlots : MvPolynomial SlotVar Bool →ₐ[Bool] MvPolynomial (Fin 4) Bool :=
  MvPolynomial.killCompl Sum.inl_injective

abbrev SlotPoly := MvPolynomial SlotVar Bool

noncomputable def exponent4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b +
    Finsupp.single 2 c + Finsupp.single 3 d

noncomputable def monomial4 (a b c d : ℕ) : MvPolynomial (Fin 4) Bool :=
  monomial (exponent4 a b c d) true

noncomputable def actualSourceColumn (i : Fin 13) : MvPolynomial (Fin 4) Bool :=
  match i.val with
  | 0 => monomial4 0 0 0 0 + monomial4 1 0 0 0 +
      monomial4 0 0 1 0 + monomial4 1 0 1 0
  | 1 => monomial4 0 0 0 0 + monomial4 1 0 0 0 +
      monomial4 0 0 0 1 + monomial4 1 0 0 1
  | 2 => monomial4 0 0 1 1 + monomial4 1 0 1 1
  | 3 => monomial4 0 0 0 0 + monomial4 0 1 0 0 +
      monomial4 0 0 1 0 + monomial4 0 1 1 0
  | 4 => monomial4 0 0 0 0 + monomial4 0 1 0 0 +
      monomial4 0 0 0 1 + monomial4 0 1 0 1
  | 5 => monomial4 0 0 1 1 + monomial4 0 1 1 1
  | 6 => monomial4 1 1 0 0 + monomial4 1 1 1 0
  | 7 => monomial4 1 1 0 0 + monomial4 1 1 0 1
  | 8 => monomial4 1 1 1 1
  | 9 => monomial4 2 0 0 0 + monomial4 1 0 0 0
  | 10 => monomial4 0 2 0 0 + monomial4 0 1 0 0
  | 11 => monomial4 0 0 2 0 + monomial4 0 0 1 0
  | 12 => monomial4 0 0 0 2 + monomial4 0 0 0 1
  | _ => 0

noncomputable def sourceVariableValue : SlotVar → MvPolynomial (Fin 4) Bool
  | Sum.inl j => X j
  | Sum.inr i => actualSourceColumn i

noncomputable def sourceSpecialization :
    MvPolynomial SlotVar Bool →+* MvPolynomial (Fin 4) Bool :=
  (MvPolynomial.aeval sourceVariableValue).toRingHom

def HasSlotDegreeAtMostOne (p : SlotPoly) : Prop :=
  ∀ d ∈ p.support, (slotPart d).degree ≤ 1


