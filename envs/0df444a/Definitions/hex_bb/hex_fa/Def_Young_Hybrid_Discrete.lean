-- Prove2me | Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
-- name    : Young_Hybrid_Discrete
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:11.813815+00:00
-- url     : https://prove2.me/theorems/bbfa53cd-0c5f-5edf-b958-2f9537a51bc6
-- title:
--   Young hybrid large sieve: Discrete definitions
-- statement:
--   Definitions for module `Discrete` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.familyIndex`: Triples $(q, b, s)$: $1 \le  q \le  Q$ with $(q, k) = 1$, $0 \le  b < q$ with $(b, q) = 1$, $0 \le  s < k$.
--   - `Young.Hybrid.familyPoint`: The point $b/q - s/k$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Mathlib

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/

/-- Triples `(q, b, s)`: `1 ≤ q ≤ Q` with `(q, k) = 1`, `0 ≤ b < q` with `(b, q) = 1`,
`0 ≤ s < k`. -/
def familyIndex (Q k : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  ((Icc 1 Q).filter fun q ↦ Nat.Coprime q k).sigma fun q ↦
    ({b ∈ range q | Nat.Coprime b q} ×ˢ range k)

/-- The point `b/q − s/k`. -/
noncomputable def familyPoint (k : ℕ) (p : Σ _ : ℕ, ℕ × ℕ) : ℝ :=
  (p.2.1 : ℝ) / p.1 - (p.2.2 : ℝ) / k







/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]







end zmod

/-! ### One modulus `q` -/









end Young.Hybrid


