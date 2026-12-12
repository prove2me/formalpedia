-- Prove2me | Definitions.hex_41.hex_43.Def_OptORAMBounds
-- name    : OptORAMBounds
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T20:38:34.601729+00:00
-- url     : https://prove2.me/theorems/4143474b-5fc4-5e64-8bd7-43b708381bfb
-- title:
--   OptORAMa headline cost and error bounds
-- statement:
--   The two bound functions of the OptORAMa headline (Theorem 9.2 / Corollary 9.3), with ℓ = ⌊log₂ λ⌋ and L = ⌈log₂ N⌉: the security error err(w,N,λ,T) = T·(N+1)²·ℓ^(−ℓ/2) for T ≤ 2^w (and 1 otherwise), and the total cost bound costBound(N,λ,T) = 2^1200·T·(L + L²/ℓ² + ⌊log₂ ℓ⌋^9 + 1). Identical to the definitions inside the earlier statement OptORAM.optorama, moved to a definitions file.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Theorem 9.2 / Corollary 9.3

import Mathlib

-- Rationale: the cost and error bound functions of the OptORAMa headline, moved out of the theorem statement so the platform checker can parse it.

namespace OptORAM


/-- Security error of the OptORAMa construction after `T` accesses, with `ℓ = ⌊log₂ λ⌋`:
`T · (N+1)² · ℓ^(-ℓ/2)` (i.e. `T N² λ^(-Ω(log log λ))`), for `T ≤ 2^w`
(the CPU derives fresh per-rebuild hash keys from a counter that fits in a word). -/
noncomputable def err (w N lam T : ℕ) : ℝ :=
  if T ≤ 2 ^ w then
    (T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
  else 1

/-- Total cost bound after `T` accesses: `2^1200 · T · (L + L²/ℓ² + (log₂ ℓ)^9 + 1)` with
`L = ⌈log₂ N⌉`, `ℓ = ⌊log₂ λ⌋` — amortized `O(log N (1 + log N / log² λ) + log⁹ log λ)`. -/
noncomputable def costBound (N lam T : ℕ) : ℝ :=
  let L : ℝ := Nat.clog 2 N
  let l : ℝ := Nat.log 2 lam
  2 ^ 1200 * (T : ℝ) * (L + L ^ 2 / l ^ 2 + (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1)

end OptORAM


