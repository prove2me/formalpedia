-- Prove2me | Definitions.hex_08.hex_d0.Def_Sublemma_Defs_mo_308307
-- name    : Sublemma_Defs_mo_308307
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:35.104674+00:00
-- url     : https://prove2.me/theorems/08d0f0a3-f2a2-572f-a385-5bcd352d178e
-- title:
--   Definitions for An obstruction to a smooth lattice pentagon
-- statement:
--   Supporting definitions for An obstruction to a smooth lattice pentagon.
-- source:
--   https://mathoverflow.net/questions/308307

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Sublemma.Defs.mo_308307
namespace Problem

def det2 (a b : ℤ × ℤ) : ℤ := a.1 * b.2 - a.2 * b.1

def edge {k : ℕ} (v : ZMod k → ℤ × ℤ) (i : ZMod k) : ℤ × ℤ := v (i + 1) - v i

def IsSmoothUnitEdgePolygon {k : ℕ} (v : ZMod k → ℤ × ℤ) : Prop :=
  Function.Injective v ∧
    (∀ i j : ZMod k, 0 ≤ det2 (edge v i) (v j - v i)) ∧
    (∀ i : ZMod k, Int.gcd (edge v i).1 (edge v i).2 = 1) ∧
    (∀ i : ZMod k, det2 (edge v i) (edge v (i + 1)) = 1)

end Problem

open Problem
end Sublemma.Defs.mo_308307


