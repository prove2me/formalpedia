-- Prove2me | Definitions.hex_ca.hex_56.Def_DiasRalphCVRepeater_NLA
-- name    : DiasRalphCVRepeater_NLA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:57.362056+00:00
-- url     : https://prove2.me/theorems/ca5680b7-a61a-5b3b-9cf3-6b929979d828
-- title:
--   Noiseless linear amplifier with $N$ quantum scissors: $\hat T_N=\hat\Pi_Ng^{\hat n}$, eqs. (21)-(22)
-- statement:
--   The NLA with $N$ quantum scissors and gain $g$ acts as $\hat T_N=\hat\Pi_Ng^{\hat n}$ (21), with the truncation operator (22)
--   $$\hat\Pi_N=\Big(\frac1{g^2+1}\Big)^{N/2}\sum_{n=0}^N\frac{N!}{(N-n)!\,N^n}|n\rangle\langle n| .$$
--   $\hat\Pi_N$ is diagonal and annihilates $|n\rangle$ for $n>N$, so $\hat T_N$ is the finite-rank diagonal operator $(\hat T_Nv)_n=\langle n|\hat\Pi_N|n\rangle g^nv_n$; it is defined that way, and no unbounded $g^{\hat n}$ is needed.
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, eqs. (21)-(22), p. 6

import Mathlib

/-!
# Noiseless linear amplifier with `N` quantum scissors

Dias, Ralph, arXiv:1611.02794v1, eqs. (21)-(22), p. 6:
`T̂_N = Π̂_N g^{n̂}`, `Π̂_N = (1/(g²+1))^{N/2} ∑_{n=0}^N N!/((N−n)! Nⁿ) |n⟩⟨n|`.

`Π̂_N` is diagonal in the number basis and kills `|n⟩` for `n > N`, so `T̂_N` is the finite-rank
diagonal operator with entries `truncPi g N n * gⁿ`; it is defined that way on coefficient
vectors (no unbounded `g^{n̂}` is needed).
-/

noncomputable section

namespace DiasRalphCVRepeater

/-- Diagonal entries of the truncation operator `Π̂_N` (22):
`⟨n|Π̂_N|n⟩ = (1/(g²+1))^{N/2} N!/((N−n)! Nⁿ)` for `n ≤ N`, and `0` for `n > N`. -/
def truncPi (g : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then
    Real.sqrt ((1 / (g ^ 2 + 1)) ^ N) *
      ((Nat.factorial N : ℝ) / ((Nat.factorial (N - n) : ℝ) * (N : ℝ) ^ n))
  else 0

/-- The NLA operation `T̂_N = Π̂_N g^{n̂}` (21) on a coefficient vector:
`(T̂_N v)ₙ = ⟨n|Π̂_N|n⟩ gⁿ vₙ`. -/
def nla (g : ℝ) (N : ℕ) (v : ℕ → ℂ) : ℕ → ℂ :=
  fun n => ((truncPi g N n * g ^ n : ℝ) : ℂ) * v n

end DiasRalphCVRepeater


