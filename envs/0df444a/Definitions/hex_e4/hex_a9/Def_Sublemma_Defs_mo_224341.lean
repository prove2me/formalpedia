-- Prove2me | Definitions.hex_e4.hex_a9.Def_Sublemma_Defs_mo_224341
-- name    : Sublemma_Defs_mo_224341
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:37.705496+00:00
-- url     : https://prove2.me/theorems/e4a96e22-be65-56f2-af31-7b51223b83b4
-- title:
--   Definitions for A trace-zero quadratic form on sign pairs
-- statement:
--   Supporting definitions for A trace-zero quadratic form on sign pairs.
-- source:
--   https://mathoverflow.net/questions/224341

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_224341
namespace Problem

def sign (b : Bool) : ℝ := if b then 1 else -1
def form (a b : ℝ) (v : Bool × Bool) : ℝ :=
  a*(sign v.1)^2 + 2*b*(sign v.1)*(sign v.2) - a*(sign v.2)^2
noncomputable def count (a b : ℝ) : ℕ :=
  (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v)).card

end Problem

open Problem
end Sublemma.Defs.mo_224341


