-- Prove2me | Definitions.hex_3f.hex_a1.Def_Sublemma_Defs_mse_3268475
-- name    : Sublemma_Defs_mse_3268475
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:27.988687+00:00
-- url     : https://prove2.me/theorems/3fa1f213-d4bc-54ef-9fd1-201e723be783
-- title:
--   Definitions for A closed identity for a sequence of Collatz steps
-- statement:
--   Supporting definitions for A closed identity for a sequence of Collatz steps.
-- source:
--   https://math.stackexchange.com/questions/3268475

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mse_3268475
namespace Problem

def follows : List ℕ → ℕ → ℕ → Prop
  | [], n, m => n = m
  | e::es, n, m => ∃ n', 2^e*n' = 3*n+1 ∧ follows es n' m

def correction : List ℕ → ℕ
  | [] => 0
  | e::es => 3^es.length+2^e*correction es

end Problem

open Problem
end Sublemma.Defs.mse_3268475


