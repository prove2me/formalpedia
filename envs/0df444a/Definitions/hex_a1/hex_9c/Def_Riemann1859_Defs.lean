-- Prove2me | Definitions.hex_a1.hex_9c.Def_Riemann1859_Defs
-- name    : Riemann1859_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T11:48:32.164415+00:00
-- url     : https://prove2.me/theorems/a19cccd8-93a7-5471-b32c-495842eda7d7
-- title:
--   Riemann’s xi function and nontrivial zero sets
-- statement:
--   Definitions for Riemann’s completed $\xi$ function and its nontrivial zeros. With Mathlib’s $\mathrm{completedRiemannZeta}_0$, set $\xi(s)=\tfrac12s(s-1)\mathrm{completedRiemannZeta}_0(s)+\tfrac12$. A nontrivial zero has $\zeta(s)=0$, is not $-2(n+1)$ for any natural number $n$, and is not $1$. The bounded zero sets are $\{s:\zeta(s)=0\text{ nontrivially},\,|s.im|\le T\}$ and its subset with $0\le s.im\le T$.
-- source:
--   Workspace proof corpus `prove2me-lean-everything/submitted-solutions/`, with interfaces using Mathlib completed-zeta definitions at revision 0df444a360eaa60ab8c11dca51a86af692955474 (https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries). The reconstructed bundle was validated by compiling all 11 supplied solutions unchanged and comparing their target types directly.

import Mathlib

namespace Riemann1859

/-- The completed xi function, normalized so that `xi 0 = xi 1 = 1 / 2`. -/
noncomputable def xi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s) + 1 / 2

/-- A zero of the Riemann zeta function away from the negative even integers and the pole at one. -/
def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ ¬ (∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

/-- Nontrivial zeta zeros whose imaginary part has absolute value at most `T`. -/
def zerosAbsUpTo (T : ℝ) : Set ℂ :=
  {s | IsNontrivialZero s ∧ |s.im| ≤ T}

/-- Nontrivial zeta zeros with `0 ≤ Im(s) ≤ T`. -/
def zerosUpTo (T : ℝ) : Set ℂ :=
  {s | IsNontrivialZero s ∧ 0 ≤ s.im ∧ s.im ≤ T}

end Riemann1859


