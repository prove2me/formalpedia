-- Prove2me | Definitions.hex_18.hex_7e.Def_MounirSy_PellMultiplicity
-- name    : MounirSy_PellMultiplicity
-- status  : Definition
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:20:56.176728+00:00
-- url     : https://prove2.me/theorems/187e2b26-d838-527b-8c8e-41c42dc7f022
-- title:
--   Witness multiplicity at the critical indices of A260896
-- statement:
--   Write $(1+\sqrt 2)^{2i+1}=x_i+y_i\sqrt 2$ and $s_i=(y_i-1)/2$. At $n=s_i$ a witness consists of positive integers $m,u,v$ satisfying
--   $$2n^2<mu^2<2(n+1)^2,\qquad n^2<mv^2<(n+1)^2.$$
--   Its gap is $|u^2-2v^2|$. Multiplicity counts distinct values of $m$.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/003-pell-multiplicity/PellMultiplicity.lean#L16-L608

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/003-pell-multiplicity/PellMultiplicity.lean


import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Prod

noncomputable section

namespace PellMultiplicity

/-- The two integer coordinates of (1 + √2)^(2N+1). -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2, 2 * (pell n).1 + 3 * (pell n).2)
end PellMultiplicity

namespace PellMultiplicity

/-- Critical lower square-root parameter, beginning 0, 2, 14, 84, 492. -/
def s (n : ℕ) : ℤ := ((pell n).2 - 1) / 2
end PellMultiplicity

namespace PellMultiplicity

/-- The two strict intervals in A260896, with m, u, v all positive. -/
def Witness (n m u v : ℤ) : Prop :=
  0 < m ∧ 0 < u ∧ 0 < v ∧ 2*n^2 < m*u^2 ∧ m*u^2 < 2*(n+1)^2 ∧
  n^2 < m*v^2 ∧ m*v^2 < (n+1)^2
end PellMultiplicity

namespace PellMultiplicity

/-- Absolute, unnormalized gap. -/
def gap (u v : ℤ) : ℤ := |u^2 - 2*v^2|
end PellMultiplicity

namespace PellMultiplicity

/-- The literal lower bound a(s i) ≥ r, using distinct values of m. -/
def Many (i r : ℕ) : Prop :=
  ∃ S : Finset ℤ, S.card = r ∧ ∀ m ∈ S, ∃ u v : ℤ, Witness (s i) m u v
end PellMultiplicity

end


