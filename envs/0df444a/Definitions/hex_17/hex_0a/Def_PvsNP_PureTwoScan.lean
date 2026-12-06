-- Prove2me | Definitions.hex_17.hex_0a.Def_PvsNP_PureTwoScan
-- name    : PvsNP_PureTwoScan
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-06T07:36:26.529878+00:00
-- url     : https://prove2.me/theorems/170a6ab8-c5b5-5cb7-95c7-33913f83378e
-- title:
--   First acceptance at power-of-two-minus-one word lengths
-- statement:
--   Enumerate exponents from zero through the binary logarithm of one plus the input limit. Probe the length equal to two raised to that exponent minus one. Filter optional probe results by the chosen Boolean predicate and return the first surviving word.
-- source:
--   Pure power-of-two schedule for native timing certificates, https://prove2.me/theorems/c3c13f23-ea79-592a-a993-b2f939db137a .

import Mathlib

set_option autoImplicit false

namespace PvsNP.PureTwoScan

def pureLength (exponent : ℕ) : ℕ := 2^exponent-1

/-- Probe results carry their own length, and the probe is empty off the scheduled lengths. -/
def ValidProbe (probe : ℕ → Option (List Bool)) : Prop :=
  ∀ n w, probe n = some w → w.length = n ∧ ∃ a : ℕ, n+1 = 2^a

/-- Probe only the pure power-of-two lengths at or below the raw length,
carrying the accepted word out of the search. -/
def firstHit (probe : ℕ → Option (List Bool)) (accept : List Bool → Bool) (limit : ℕ) : Option (List Bool) :=
  (List.range ((limit+1).log2+1)).findSome? fun a => (probe (pureLength a)).filter accept

end PvsNP.PureTwoScan


