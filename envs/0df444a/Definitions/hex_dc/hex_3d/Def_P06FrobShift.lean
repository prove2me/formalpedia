-- Prove2me | Definitions.hex_dc.hex_3d.Def_P06FrobShift
-- name    : P06FrobShift
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:06:48.13493+00:00
-- url     : https://prove2.me/theorems/dc3d6792-17c1-533c-9f5f-320822fd3239
-- title:
--   Ordinary source polynomials for a chain of squaring gates
-- statement:
--   Over $\mathbb F_2$, the source polynomial may mix raw variables and arbitrary products of slots. A lift must vanish formally when all slots are zero and recover its target after substitution. The retained model has $k$ squaring slots and $k$ Boolean slots for their inputs. The reduced model has one raw variable and its Boolean slot. Degree is the total degree before substitution.
-- source:
--   P06, recursive substitution of acyclic squaring definitions, 12 December 2026, calculation at 15:49 UTC.

import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace P06FrobShift
open MvPolynomial
abbrev Poly (ι : Type) := MvPolynomial ι (ZMod 2)

/-- The degree is the ordinary total degree of the source polynomial, including raw variables.
    Both substitutions land in a free polynomial algebra. -/
def Lifts {ι σ : Type} (actual erased : ι → Poly σ) (t : Poly σ) (d : ℕ) : Prop :=
  ∃ p : Poly ι, p.totalDegree ≤ d ∧ bind₁ erased p = 0 ∧ bind₁ actual p = t

abbrev Input (k : ℕ) := Fin (k + 1)
abbrev Atom (k : ℕ) := Input k ⊕ (Bool × Fin k)

noncomputable def chain (k : ℕ) : Atom k → Poly (Input k)
  | .inl i => X i
  | .inr (true, i) => X i.succ + X i.castSucc ^ 2
  | .inr (false, i) => X i.castSucc ^ 2 + X i.castSucc

noncomputable def off (k : ℕ) : Atom k → Poly (Input k)
  | .inl i => X i
  | .inr _ => 0

noncomputable def kept (k : ℕ) := Lifts (chain k) (off k) (X (Fin.last k) + X 0)

noncomputable def x : Poly Unit := X ()
noncomputable def reduced (k : ℕ) := Lifts (fun z : Bool => if z then x ^ 2 + x else x)
  (fun z => if z then 0 else x) (x ^ (2 ^ k) + x)

/-- Substitution of each level by the recursively expanded power of the input. -/
noncomputable def expand (k : ℕ) (i : Input k) : Poly Unit := x ^ (2 ^ i.val)
end P06FrobShift


