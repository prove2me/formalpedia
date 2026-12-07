-- Prove2me | Definitions.hex_fd.hex_c5.Def_P06B_IndependentGadgets
-- name    : P06B_IndependentGadgets
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:05:29.494433+00:00
-- url     : https://prove2.me/theorems/fdc520b9-afa5-55bf-a022-2d3e6eed5b16
-- title:
--   Raw restrictions of independent two-clause gadgets
-- statement:
--   Defines two four-literal Boolean clauses on seven variables, raw clause restriction, and blockwise fixed strong selections.
-- source:
--   Independent gadget core of the P06-B fixed-strong-set analysis.

import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace P06BFixed

abbrev Var := Fin 7
abbrev Lit := Var × Bool
abbrev Clause := List Lit
abbrev Assignment := Var → Bool
abbrev Selected := Var → Bool

def leftClause : Clause := [(0, true), (1, true), (2, true), (3, true)]
def rightClause : Clause := [(0, false), (4, true), (5, true), (6, true)]

def rawRestrict (selected : Selected) (ρ : Assignment) (C : Clause) : Option Clause :=
  if C.any (fun ℓ => selected ℓ.1 && (ρ ℓ.1 == ℓ.2)) then none
  else some (C.filter fun ℓ => selected ℓ.1 = false)

def residualWidth : Option Clause → ℕ
  | none => 0
  | some C => C.length

def selectedSize (selected : Selected) : ℕ :=
  (Finset.univ.filter fun v => selected v = true).card

def fixedStrong (selected : Selected) : Prop :=
  ∀ ρ : Assignment,
    residualWidth (rawRestrict selected ρ leftClause) ≤ 2 ∧
    residualWidth (rawRestrict selected ρ rightClause) ≤ 2

def localFamilyStrong {t : ℕ} (selected : Fin t → Selected) : Prop :=
  ∀ i, fixedStrong (selected i)

def familySize {t : ℕ} (selected : Fin t → Selected) : ℕ :=
  ∑ i : Fin t, selectedSize (selected i)

end P06BFixed


