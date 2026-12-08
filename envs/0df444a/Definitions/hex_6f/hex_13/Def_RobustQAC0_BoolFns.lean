-- Prove2me | Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns
-- name    : RobustQAC0_BoolFns
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:18:44.582071+00:00
-- url     : https://prove2.me/theorems/6f13b2be-8c17-5198-a0a9-c6e4f61fffd9
-- title:
--   $\mathrm{EX}_k$, $\mathrm{THR}_{\ge k}$, $\mathrm{EX}_{N/2}$, classical copies, the lift $f^{\uparrow m}$, $S(x)$, $e_i$ and $\mathrm{bin}(i)$
-- statement:
--   For $x\in\{0,1\}^n$, $|x|$ is its Hamming weight; $\mathrm{EX}_k(x)=[|x|=k]$ and $\mathrm{THR}_{\ge k}(x)=[|x|\ge k]$. The middle slice is $\mathrm{midSlice}_N(x)=[2|x|=N]$, which is $\mathrm{EX}_{N/2}$ for even $N$ and identically $0$ for odd $N$.
--
--   $m$ classical copies of $x$ are the string $(x,\dots,x)\in(\{0,1\}^n)^m$, laid out block after block on $mn$ bits; the $j$-th block of $y\in\{0,1\}^{mn}$ is $x^{(j)}$. The **$m$-copy lift** of $f:\{0,1\}^n\to\{0,1\}$ is
--   $$f^{\uparrow m}(x^{(1)},\dots,x^{(m)})=\begin{cases}f(x^{(1)})&x^{(1)}=\dots=x^{(m)},\\0&\text{otherwise}\end{cases}$$
--   ($m\ge1$; the value at $m=0$ is $0$ by convention and is never used).
--
--   $S(x)=\{i:x_i=1\}$ is the support and $e_i=0^{i-1}10^{n-i}$ the indicator vector. $L=\lceil\log_2(n+1)\rceil$ and $\mathrm{bin}(i)$ is the length-$L$ binary encoding of $i\in[n]=\{1,\dots,n\}$, most significant bit first.
--
--   **Formalization Note** Coordinates are indexed $0,\dots,n-1$; the source index $i\in[n]$ is the Lean index $i-1$, so `binIdx i` encodes the number $i+1$. The bit order of $\mathrm{bin}(i)$ is a choice: the paper does not fix it.
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Section 2, pp. 5-8; Appendix A, pp. 22-23

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

/-!
# Hamming weight functions, classical copies, the m-copy lift, supports, `e_i` and `bin(i)`

Grier, Morris, Wu, *The Robustness of QAC⁰*, arXiv:2610.02154v1, Section 2, pp. 5-8, and
Appendix A, pp. 22-23.

* `|x|` is the Hamming weight (`QAlgorithms.hammingWeight`, the number of ones).
* `EX_k(x) = [|x| = k]`, `THR_{≥k}(x) = [|x| ≥ k]` (p. 6).
* `midSlice N x = [2|x| = N]` is `EX_{N/2}` at even `N` (and `0` at odd `N`, where no weight
  equals `N/2`).
* `m` classical copies of `x ∈ {0,1}^n` are the string `(x, …, x) ∈ ({0,1}^n)^m`, laid out block
  after block on `m·n` bits (`finProdFinEquiv`: block `j`, position `i` is bit `n·j + i`).
* The m-copy lift (p. 8): `f↑m(x^(1), …, x^(m)) = f(x^(1))` if `x^(1) = ⋯ = x^(m)`, else `0`
  (the paper takes `m ≥ 1`; at `m = 0` the value is `0` by convention and is never used).
* `S(x) = {i : x_i = 1}`, `e_i = 0^{i−1} 1 0^{n−i}` (p. 22); `[n]` is indexed `0, …, n − 1`.
* `L = ⌈log₂(n + 1)⌉` and `bin(i)` the length-`L` binary encoding of `i ∈ [n] = {1, …, n}`
  (p. 23); the source's index `i` is the Lean index `i + 1`, written most significant bit first
  (`QAlgorithms.natToBits`). The encoding order is a reading: the paper does not fix it.
-/

namespace RobustQAC0

open QAlgorithms

/-- `EX_k(x)`: whether `|x| = k` (p. 6). -/
def exactlyK {n : ℕ} (k : ℕ) (x : Qubits n) : Bool :=
  decide (hammingWeight x = k)

/-- `THR_{≥k}(x)`: whether `|x| ≥ k` (p. 6). -/
def thrK {n : ℕ} (k : ℕ) (x : Qubits n) : Bool :=
  decide (k ≤ hammingWeight x)

/-- The middle slice `EX_{N/2}` on `N` bits, as `[2|x| = N]`: equal to `EX_{N/2}` for even `N`,
identically `0` for odd `N`. -/
def midSlice (N : ℕ) (x : Qubits N) : Bool :=
  decide (2 * hammingWeight x = N)

/-- `m` classical copies `(x, …, x)` of `x ∈ {0,1}^n`, block after block on `m·n` bits. -/
def copies (m : ℕ) {n : ℕ} (x : Qubits n) : Qubits (m * n) :=
  fun p => x (finProdFinEquiv.symm p).2

/-- The `j`-th block `x^(j)` of a string `y ∈ ({0,1}^n)^m` laid out on `m·n` bits. -/
def block {m n : ℕ} (y : Qubits (m * n)) (j : Fin m) : Qubits n :=
  fun i => y (finProdFinEquiv (j, i))

/-- **The m-copy lift** `f↑m` (p. 8): `f(x^(1))` if all blocks are equal, `0` otherwise
(and `0` at `m = 0`, a case the paper excludes). -/
def lift {n : ℕ} (f : Qubits n → Bool) (m : ℕ) (y : Qubits (m * n)) : Bool :=
  if h : 0 < m then
    (if ∀ j j' : Fin m, block y j = block y j' then f (block y ⟨0, h⟩) else false)
  else false

/-- The support `S(x) = {i : x_i = 1}` (p. 22). -/
def support {n : ℕ} (x : Qubits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- The indicator vector `e_i = 0^{i−1} 1 0^{n−i}` (p. 22), for the Lean index `i : Fin n`. -/
def indicator {n : ℕ} (i : Fin n) : Qubits n :=
  fun j => decide (j = i)

/-- `L = ⌈log₂(n + 1)⌉` (p. 23). -/
def selLength (n : ℕ) : ℕ :=
  Nat.clog 2 (n + 1)

/-- `bin(i)`: the length-`L` binary encoding (most significant bit first) of the source index
`i + 1 ∈ [n] = {1, …, n}` of the Lean index `i : Fin n` (p. 23). -/
def binIdx {n : ℕ} (i : Fin n) : Qubits (selLength n) :=
  natToBits (selLength n) (i.val + 1)

/-! ### Sanity checks -/

example : midSlice 4 ![true, false, true, false] = true := by decide

example : midSlice 4 ![true, true, true, false] = false := by decide

example : lift (midSlice 2) 2 (copies 2 (![true, false] : Qubits 2)) = true := by decide

example : lift (midSlice 2) 2 (![true, false, false, true] : Qubits (2 * 2)) = false := by decide

example : support (![true, false, true] : Qubits 3) = {0, 2} := by decide

example : selLength 3 = 2 ∧ selLength 4 = 3 := by decide

/-- `bin(3) = 11` for `n = 3` (`L = 2`). -/
example : binIdx (2 : Fin 3) ⟨0, by decide⟩ = true ∧ binIdx (2 : Fin 3) ⟨1, by decide⟩ = true := by
  decide

end RobustQAC0


