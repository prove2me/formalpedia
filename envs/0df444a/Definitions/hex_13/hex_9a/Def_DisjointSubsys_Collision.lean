-- Prove2me | Definitions.hex_13.hex_9a.Def_DisjointSubsys_Collision
-- name    : DisjointSubsys_Collision
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:21.408437+00:00
-- url     : https://prove2.me/theorems/139af2ad-5514-537a-b962-a3962d66b41d
-- title:
--   The collision count $c_I(t')$ of Eq. (3.4)
-- statement:
--   For an interval $I$ of $n_I$ qudits and a time step $t'\ge1$, the number of intersections of two random walkers is (Eq. (3.4))
--   $$c_I(t')=\frac{n_I}{2t'}\binom{2t'}{t'-n_I/2}.$$
--
--   **Formalization Note** The binomial coefficient $\binom{2t'}{x}$ is $0$ unless $x\in\{0,1,\dots,2t'\}$. For odd $n_I$ the lower index $t'-n_I/2$ is not an integer and $c_I(t')$ is read as $0$; for even $n_I$ and $t'<n_I/2$ the lower index is negative and $c_I(t')=0$.
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Eq. (3.4), p. 23

import Mathlib

/-!
# The collision count `c_I(t')` (Eq. (3.4))

Fan, Hunter-Jones, Karch, Kum, Mittal, arXiv:2609.00126v1, Eq. (3.4), p. 23:
`c_I(t') = (n_I / (2t')) · binom(2t', t' − n_I/2)` for an interval `I` of `n_I` qudits.

The binomial coefficient `binom(2t', x)` is `0` unless `x ∈ {0, 1, …, 2t'}`; for odd `n_I` the
lower index `t' − n_I/2` is not an integer and the coefficient is read as `0`.
-/

noncomputable section

namespace DisjointSubsys

/-- `c_I(t') = (n_I/(2t')) · binom(2t', t' − n_I/2)` (Eq. (3.4)), with the binomial coefficient
`0` when its lower index `t' − n_I/2` is negative or not an integer. -/
def collisionCount (nI t' : ℕ) : ℝ :=
  if nI % 2 = 0 ∧ nI / 2 ≤ t' then
    (nI : ℝ) / (2 * t') * ((Nat.choose (2 * t') (t' - nI / 2) : ℕ) : ℝ)
  else 0

end DisjointSubsys


