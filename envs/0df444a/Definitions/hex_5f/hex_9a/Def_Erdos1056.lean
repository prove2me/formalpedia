-- Prove2me | Definitions.hex_5f.hex_9a.Def_Erdos1056
-- name    : Erdos1056
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:11:13.601076+00:00
-- url     : https://prove2.me/theorems/5f9afd3e-5492-5ddd-b335-dd7b6f9e814d
-- title:
--   Erdős Problem 1056: interval products mod p, and a fast product for the kernel
-- statement:
--   - `AllModProdEqualsOne p b` (as in Formal Conjectures): for the consecutive intervals $[b_i, b_{i+1})$, $0 \le i < k$, every product $\prod_{n \in [b_i, b_{i+1})} n$ is $\equiv 1 \pmod p$.
--   - `slowProd p a n` is $a(a+1)\cdots(a+n-1) \bmod p$, one factor at a time.
--   - `prodTree p d a n` is the same product for $n \le 64 \cdot 2^d$, computed by halving the range down to blocks of 64 factors; it exists so that the Lean kernel can check large products quickly.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq

namespace Erdos1056

/-- The products of the consecutive intervals `[boundaries i, boundaries (i + 1))` are all `≡ 1`
modulo `p` (the Formal Conjectures statement of Erdős Problem 1056). -/
def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]

/-- `slowProd p a n = (a (a + 1) ⋯ (a + n − 1)) mod p`, one factor at a time. -/
def slowProd (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n + 1 => slowProd p a n * (a + n) % p

/-- `prodTree p d a n = (a (a + 1) ⋯ (a + n − 1)) mod p` for `n ≤ 64 · 2^d`: the range is halved
until blocks of 64 factors remain, which are multiplied out at once. Written so that the kernel
can evaluate it quickly. -/
def prodTree (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => if n = 64 then a * (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) * (a + 9) * (a + 10) * (a + 11) * (a + 12) * (a + 13) * (a + 14) * (a + 15) * (a + 16) * (a + 17) * (a + 18) * (a + 19) * (a + 20) * (a + 21) * (a + 22) * (a + 23) * (a + 24) * (a + 25) * (a + 26) * (a + 27) * (a + 28) * (a + 29) * (a + 30) * (a + 31) * (a + 32) * (a + 33) * (a + 34) * (a + 35) * (a + 36) * (a + 37) * (a + 38) * (a + 39) * (a + 40) * (a + 41) * (a + 42) * (a + 43) * (a + 44) * (a + 45) * (a + 46) * (a + 47) * (a + 48) * (a + 49) * (a + 50) * (a + 51) * (a + 52) * (a + 53) * (a + 54) * (a + 55) * (a + 56) * (a + 57) * (a + 58) * (a + 59) * (a + 60) * (a + 61) * (a + 62) * (a + 63) % p else slowProd p a n
  | d + 1, a, n =>
    if n ≤ 64 * 2 ^ d then prodTree p d a n
    else prodTree p d a (64 * 2 ^ d) * prodTree p d (a + 64 * 2 ^ d) (n - 64 * 2 ^ d) % p

end Erdos1056


