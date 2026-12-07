-- Prove2me | Definitions.hex_0e.hex_4f.Def_WernerTwoCopy_Vec
-- name    : WernerTwoCopy_Vec
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:54.662055+00:00
-- url     : https://prove2.me/theorems/0e4fbb98-28cb-5e01-9ab1-13080966826e
-- title:
--   Row-major vectorization $\mathrm{vec}:M_{d_1,d_2}(\mathbb C)\to\mathbb C^{d_1}\otimes\mathbb C^{d_2}$
-- statement:
--   For $X\in M_{d_1,d_2}(\mathbb C)$ the **row-major vectorization** is
--
--   $$
--   \mathrm{vec}(X)=\sum_{a=1}^{d_1}\sum_{b=1}^{d_2}X_{ab}\,e_a\otimes f_b ,
--   $$
--
--   that is, the coordinate of $\mathrm{vec}(X)$ at the basis vector $e_a\otimes f_b$ is $X_{ab}$. It turns matrices into bipartite vectors and is used to compute partial traces of rank-one operators.
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Eq. (17), p. 5

import Mathlib

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# Row-major vectorization

arXiv:2607.24309v1, Eq. (17), p. 5: `vec X = Σ_{a,b} X_{ab} e_a ⊗ f_b`, i.e. `(vec X)(a, b) = X_{ab}`.
-/

variable {m n : Type*} [Fintype m] [Fintype n]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Row-major vectorization `vec X = Σ_{a,b} X_{ab} e_a ⊗ f_b`, i.e. `(vec X)(a, b) = X_{ab}`
(Eq. (17)). -/
def vec (X : Matrix m n ℂ) : m × n → ℂ := fun ab => X ab.1 ab.2

end WernerTwoCopy


