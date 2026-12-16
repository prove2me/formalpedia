-- Prove2me | Definitions.hex_b4.hex_11.Def_Sublemma_Defs_oeis_a261491
-- name    : Sublemma_Defs_oeis_a261491
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:20:01.295741+00:00
-- url     : https://prove2.me/theorems/b411eaa6-f915-5f1d-a2b6-4942e1e851f6
-- title:
--   Definitions for A261491 and the parity of polyomino perimeters
-- statement:
--   Supporting definitions for A261491 and the parity of polyomino perimeters.
-- source:
--   https://oeis.org/A261491

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a261491
namespace Problem

abbrev Cell := Int × Int

def Adjacent (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) ∨
    (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1))

def IsPolyomino (S : Finset Cell) : Prop :=
  S.Nonempty ∧
    ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adjacent a b) x y

noncomputable def perimeter (S : Finset Cell) : Nat := by
  classical
  exact 4 * S.card - ((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card

def IsMinimumPerimeter (n p : Nat) : Prop :=
  ∃ S : Finset Cell,
    IsPolyomino S ∧ S.card = n ∧ perimeter S = p ∧
      ∀ T : Finset Cell, IsPolyomino T → T.card = n → p ≤ perimeter T

end Problem

open Problem
end Sublemma.Defs.oeis_a261491


