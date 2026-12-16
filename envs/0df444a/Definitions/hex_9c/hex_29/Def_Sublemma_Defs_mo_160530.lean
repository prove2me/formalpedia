-- Prove2me | Definitions.hex_9c.hex_29.Def_Sublemma_Defs_mo_160530
-- name    : Sublemma_Defs_mo_160530
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:58.732483+00:00
-- url     : https://prove2.me/theorems/9c29f2c7-8615-5a85-ba46-3a7e9d1e2164
-- title:
--   Definitions for Nonextendable partial Hadamard matrices with four columns
-- statement:
--   Supporting definitions for Nonextendable partial Hadamard matrices with four columns.
-- source:
--   https://mathoverflow.net/questions/160530

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Sublemma.Defs.mo_160530
namespace Problem

def sgn (b : Bool) : ℤ := if b then 1 else -1

def dot {n : ℕ} (r s : Fin n → Bool) : ℤ := ∑ k, sgn (r k) * sgn (s k)

def Ortho {m n : ℕ} (M : Fin m → Fin n → Bool) : Prop :=
  ∀ i j, i ≠ j → dot (M i) (M j) = 0

end Problem

open Problem
end Sublemma.Defs.mo_160530


