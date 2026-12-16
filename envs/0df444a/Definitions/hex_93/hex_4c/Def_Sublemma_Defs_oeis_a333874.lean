-- Prove2me | Definitions.hex_93.hex_4c.Def_Sublemma_Defs_oeis_a333874
-- name    : Sublemma_Defs_oeis_a333874
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:27.85068+00:00
-- url     : https://prove2.me/theorems/934c3900-feae-5fce-8ffd-8b95a5c217e6
-- title:
--   Definitions for A333874 and equal products at consecutive integers
-- statement:
--   Supporting definitions for A333874 and equal products at consecutive integers.
-- source:
--   https://oeis.org/A333874

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a333874
namespace Problem

def f (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 1)

end Problem

open Problem
end Sublemma.Defs.oeis_a333874


