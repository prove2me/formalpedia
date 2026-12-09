-- Prove2me | Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
-- name    : PrimeEndings_Wheel30
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:51:21.784063+00:00
-- url     : https://prove2.me/theorems/2e5ad461-2caf-5399-be44-024e959eec8f
-- title:
--   Numbers ending in 1, 3, 7 or 9 that are not multiples of 3
-- statement:
--   A natural number $n$ *survives* the wheel-30 sieve when its last decimal digit is $1$, $3$, $7$ or $9$ and $3 \nmid n$:
--
--   $$\operatorname{survives}(n) \iff \bigl(n \bmod 10 \in \{1,3,7,9\}\bigr) \wedge \bigl(n \bmod 3 \neq 0\bigr).$$
--
--   The last-digit condition says $\gcd(n,10)=1$, so the survivors are exactly the numbers not divisible by $2$, $3$ or $5$: $1, 7, 11, 13, 17, 19, 23, 29, 31, \dots$ (OEIS A007775). Every prime above $5$ survives, and $8$ of every $30$ consecutive integers survive, so the sieve keeps candidate primes while discarding $22/30$ of all numbers.
--
--   **Formalization Note.** Declared as `PrimeEndings.Wheel30.survives` with a `DecidablePred` instance, so counts such as `Nat.count survives n` compute. It is distinct from `PrimeEndings.Survives` in `Def_PrimeEndings_Defs`, which describes the full sieve.
-- source:
--   OEIS A007775, Numbers not divisible by 2, 3 or 5 (density 4/15, a(n+8) = a(n) + 30): https://oeis.org/A007775

import Mathlib

namespace PrimeEndings.Wheel30

/-- `survives n`: the last decimal digit of `n` is 1, 3, 7 or 9, and `n` is not a multiple of 3.
Equivalently, `n` is not divisible by 2, 3 or 5 (OEIS A007775). -/
def survives (n : ℕ) : Prop :=
  (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) ∧ n % 3 ≠ 0

instance : DecidablePred survives := fun n ↦ by unfold survives; infer_instance

end PrimeEndings.Wheel30


