-- Prove2me | Definitions.hex_4c.hex_f7.Def_QMarkovRobust_Symmetric
-- name    : QMarkovRobust_Symmetric
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:53.646932+00:00
-- url     : https://prove2.me/theorems/4cf74d31-e83a-5620-b81e-accb3af6e286
-- title:
--   Swap operator and the symmetric and antisymmetric projectors on $\mathbb C^d\otimes\mathbb C^d$
-- statement:
--   On $\mathbb C^d\otimes\mathbb C^d$ the **swap** is $F|a\rangle|c\rangle=|c\rangle|a\rangle$. The projector onto the **symmetric subspace** is $\Pi_+=(1+F)/2$, and onto the **antisymmetric subspace** $\Pi_-=(1-F)/2$. They have ranks $d(d+1)/2$ and $d(d-1)/2$ (Theorem 5, Example 7).
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Theorem 5 and Example 7, pp. 11-12

import Mathlib

/-!
# Swap, symmetric and antisymmetric subspaces of `ℂ^d ⊗ ℂ^d`

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Theorem 5 and Example 7, pp. 11-12.
-/

noncomputable section

namespace QMarkovRobust

/-- The swap operator `F |a⟩|c⟩ = |c⟩|a⟩` on `ℂ^d ⊗ ℂ^d`. -/
def swapOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- The projector `Π_+ = (1 + F)/2` onto the symmetric subspace of `ℂ^d ⊗ ℂ^d`. -/
def symProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOp d)

/-- The projector `Π_- = (1 − F)/2` onto the antisymmetric subspace of `ℂ^d ⊗ ℂ^d`. -/
def antiProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 / 2 : ℂ) • (1 - swapOp d)

end QMarkovRobust


