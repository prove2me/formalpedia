-- Prove2me | Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
-- name    : ZSZLPCodes_BinaryCodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:40.968073+00:00
-- url     : https://prove2.me/theorems/742d7fd3-772f-583f-91af-de55fe252289
-- title:
--   Binary codes, row space, nontrivial CSS logicals, distances $d$, $d_X$, $d_Z$ and the dimension formula
-- statement:
--   All arithmetic is over $\mathbb F_2$. For a binary matrix $H$:
--
--   * $\ker H=\{v: Hv=0\}$ and $\mathrm{rs}\,H$ is the $\mathbb F_2$-span of the rows of $H$.
--   * The **minimum distance** of the classical code $\ker H$ is $d=\min\{\mathrm{wt}(v): Hv=0,\ v\ne0\}\in\mathbb N\cup\{\infty\}$, with $d=\infty$ when $\ker H=0$.
--   * For a CSS code with check matrices $H_X,H_Z$ (Section 3.2): $x$ is a **nontrivial logical $\bar X$** if $x\in\ker H_Z\setminus\mathrm{rs}\,H_X$, and $z$ is a **nontrivial logical $\bar Z$** if $z\in\ker H_X\setminus\mathrm{rs}\,H_Z$. $d_X$ and $d_Z$ are the least weights of nontrivial $\bar X$ and $\bar Z$ logicals ($\infty$ if there is none), and $d=\min(d_X,d_Z)$.
--   * The CSS dimension formula $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z$ and the classical dimension $k=n-\mathrm{rank}\,H$ are computed in $\mathbb Z$.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 3.2, p. 20; Appendix C, pp. 50–52

import Mathlib

open Matrix

namespace ZSZLPCodes

/-!
# Binary linear codes, CSS logicals and distances

arXiv:2607.27644v1, Section 3.2 (p. 20) and Appendix C (pp. 50–52).

All arithmetic is over `F₂ = ZMod 2`. For a check matrix `H` with row index `m` and column index
`n`, `ker H = {v : H v = 0}` and `rs H` is the `F₂`-span of the rows of `H`. Distances take values
in `ℕ∞`; the infimum of the empty set is `⊤` (no junk value `0`).
-/

variable {m m' n : Type*} [Fintype n]

/-- The row space `rs H` of a binary matrix: the `F₂`-span of its rows. -/
def rowSpace (H : Matrix m n (ZMod 2)) : Submodule (ZMod 2) (n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range H)

/-- Minimum distance `d(C)` of the classical code `C = ker H`: the least Hamming weight of a nonzero
codeword, `⊤` when `ker H = 0`. -/
noncomputable def codeDistance (H : Matrix m n (ZMod 2)) : ℕ∞ :=
  ⨅ (v : n → ZMod 2) (_ : H *ᵥ v = 0) (_ : v ≠ 0), (hammingNorm v : ℕ∞)

/-- `x` is a nontrivial logical `X̄` operator of the CSS code `(H_X, H_Z)`: `x ∈ ker H_Z \ rs H_X`. -/
def IsXLogical (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) (x : n → ZMod 2) : Prop :=
  HZ *ᵥ x = 0 ∧ x ∉ rowSpace HX

/-- `z` is a nontrivial logical `Z̄` operator of the CSS code `(H_X, H_Z)`: `z ∈ ker H_X \ rs H_Z`. -/
def IsZLogical (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) (z : n → ZMod 2) : Prop :=
  HX *ᵥ z = 0 ∧ z ∉ rowSpace HZ

/-- `d_X`: the least weight of a nontrivial logical `X̄` (`⊤` if there is none). -/
noncomputable def xDistance (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) : ℕ∞ :=
  ⨅ (x : n → ZMod 2) (_ : IsXLogical HX HZ x), (hammingNorm x : ℕ∞)

/-- `d_Z`: the least weight of a nontrivial logical `Z̄` (`⊤` if there is none). -/
noncomputable def zDistance (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) : ℕ∞ :=
  ⨅ (z : n → ZMod 2) (_ : IsZLogical HX HZ z), (hammingNorm z : ℕ∞)

/-- The CSS code distance `d = min(d_X, d_Z)` (Section 3.2). -/
noncomputable def cssDistance (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) : ℕ∞ :=
  min (xDistance HX HZ) (zDistance HX HZ)

/-- The CSS dimension formula `k = n − rank H_X − rank H_Z`, computed in `ℤ` (no truncated
subtraction). It is the number of logical qubits when `H_X H_Zᵀ = 0`. -/
noncomputable def cssDim (HX : Matrix m n (ZMod 2)) (HZ : Matrix m' n (ZMod 2)) : ℤ :=
  (Fintype.card n : ℤ) - (HX.rank : ℤ) - (HZ.rank : ℤ)

/-- The classical dimension `k = n − rank H` of `ker H`, computed in `ℤ`. -/
noncomputable def classicalDim (H : Matrix m n (ZMod 2)) : ℤ :=
  (Fintype.card n : ℤ) - (H.rank : ℤ)

end ZSZLPCodes


