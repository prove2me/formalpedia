-- Prove2me | Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
-- name    : CoupledMinMaxHardness_MatrixNorm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:30.128552+00:00
-- url     : https://prove2.me/theorems/b5b1387b-ff49-5e00-9075-c99871823ff1
-- title:
--   Definition F.1 — the norms ∥M∥₁, ∥M∥∞ and ∥M∥₂ of a matrix
-- statement:
--   For $M\in\mathbb R^{m\times n}$ (Definition F.1, p. 51): $\|M\|_1=\max_j\sum_i|M_{ij}|$ (maximum absolute column sum), $\|M\|_\infty=\max_i\sum_j|M_{ij}|$ (maximum absolute row sum), and $\|M\|_2=\sup_{\|x\|=1}\|Mx\|$ (Euclidean operator norm). A maximum over an empty index set, and the supremum over the empty unit sphere of $\mathbb R^0$, are $0$, the norm of an empty matrix.
-- source:
--   arXiv:2411.03248v3, Definition F.1, p. 51

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-! The induced matrix norms of Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3,
Definition F.1, p. 51: `∥M∥_{r,s} = sup_{∥x∥_r = 1} ∥Mx∥_s`, with `∥M∥_r = ∥M∥_{r,r}`, and the special
cases `∥M∥∞ = maxᵢ ∑ⱼ |Mᵢⱼ|`, `∥M∥₁ = maxⱼ ∑ᵢ |Mᵢⱼ|`. -/

/-- `∥M∥₁`, the maximum absolute column sum (`0` for a matrix without columns). -/
noncomputable def norm1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ⨆ j, ∑ i, |M i j|

/-- `∥M∥∞`, the maximum absolute row sum (`0` for a matrix without rows). -/
noncomputable def normInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ⨆ i, ∑ j, |M i j|

/-- `∥M∥₂ = sup_{∥x∥ = 1} ∥Mx∥`, the Euclidean operator norm (the set is bounded; it is empty, and
the value `0`, only for a matrix without columns, whose operator norm is `0`). -/
noncomputable def norm2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup ((fun x : Fin n → ℝ => nrm (M *ᵥ x)) '' {x | nrm x = 1})

end CoupledMinMaxHardness


