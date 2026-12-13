-- Prove2me | Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
-- name    : TP_ThreePrimes_Reduction
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:08.376732+00:00
-- url     : https://prove2.me/theorems/94fc6806-1cd2-50e8-a41e-8422b0efd5af
-- title:
--   Vinogradov's three-primes theorem (statement)
-- statement:
--   - `ThreePrimesStatement`: there is $N_0$ such that every odd $N \ge N_0$ is a sum $p + q + r$ of three primes.
--   - `ProperPrimePow n`: $n$ is a prime power but not a prime.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Reduction.lean

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**: every sufficiently large odd number is a sum of
three primes. -/
def ThreePrimesStatement : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N

/-- A prime power that is not prime. -/
def ProperPrimePow (n : ℕ) : Prop := IsPrimePow n ∧ ¬ n.Prime

instance : DecidablePred ProperPrimePow := fun n ↦ by unfold ProperPrimePow; infer_instance

end ThreePrimes


