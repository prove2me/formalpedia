-- Prove2me | Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice
-- name    : LatticeTrotter_Lattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:42.782037+00:00
-- url     : https://prove2.me/theorems/8b46ac3c-aad7-5905-a40f-332c33999f3e
-- title:
--   Lattice Hamiltonians on $n$ qubits, $H_{\mathrm{odd}}$, $H_{\mathrm{even}}$, and product-formula circuits with their gate count
-- statement:
--   The $n$-qubit space $(\mathbb C^2)^{\otimes n}$ has basis `Fin n → Fin 2`; the paper's qubit $q\in\{1,\dots,n\}$ is coordinate $q-1$.
--
--   - `embed n h j` $=I_{2^{j-1}}\otimes h\otimes I_{2^{n-j-1}}$: the two-qubit operator $h$ (a $4\times4$ matrix on $\mathbb C^2\otimes\mathbb C^2$) on qubits $j,j+1$.
--   - `bonds n` $=\{1,\dots,n-1\}$. A lattice Hamiltonian `L : LatticeHam n` is given by its two-qubit terms $h_j$; `L.term j` $=H_{j,j+1}$, `L.H` $=\sum_{j=1}^{n-1}H_{j,j+1}$, `L.Hodd` $=\sum_{j\text{ odd}}H_{j,j+1}$, `L.Heven` $=\sum_{j\text{ even}}H_{j,j+1}$ (all $j\le n-1$; for even $n$ these are the paper's sums to $n/2$ and $n/2-1$).
--   - `L.IsNormalized`: every $h_j$ ($1\le j\le n-1$) is Hermitian with $\|h_j\|\le1$, i.e. $\max_j\|H_{j,j+1}\|\le1$ (p. 1).
--   - A circuit is a list of gates $(j,\theta)$, the gate being $e^{-i\theta H_{j,j+1}}$; `L.evalCircuit c` is the ordered product (head leftmost). `oddLayer n θ`, `evenLayer n θ` contain one gate per odd/even bond; `circS1 n θ`, `circS2 n θ`, `circS2k n k θ` write out $\mathscr S_1(\theta)$, $\mathscr S_2(\theta)$, $\mathscr S_{2k}(\theta)$ of Eqs. (1)-(2) gate by gate without merging; `repeatCircuit c r` is $c$ repeated $r$ times ($r$ segments); `gateCount c` is the number of gates. Each gate is a two-qubit unitary, i.e. $O(1)$ elementary gates.
-- source:
--   arXiv:1901.00564v2, p. 1 (lattice Hamiltonian); Eqs. (1)-(2) and the gate count, p. 2; Supplementary Material Eq. (51), p. S8 (PDF 15)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Lattice Hamiltonians on `n` qubits, the even-odd splitting, and product-formula circuits

Childs and Su, arXiv:1901.00564v2, p. 1 (lattice Hamiltonian, normalization), p. 2
(Eqs. (1)-(2), segments `r`, gate complexity), Supplementary Material Eq. (51), p. S8 (PDF 15).

The `n`-qubit Hilbert space `(ℂ²)^{⊗n}` has the computational basis `Fin n → Fin 2`; the paper's
qubit `q ∈ {1, …, n}` is the coordinate `q − 1`. A two-qubit operator `h` (a `4 × 4` matrix on
`ℂ² ⊗ ℂ²`, basis `Fin 2 × Fin 2`) on the paper's bond `j ∈ {1, …, n−1}` (qubits `j`, `j+1`)
embeds as `H_{j,j+1} = I_{2^{j−1}} ⊗ h ⊗ I_{2^{n−j−1}}`.
-/

noncomputable section

namespace LatticeTrotter

/-- Operators on `n` qubits. -/
abbrev QOp (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- Two-qubit operators, on `ℂ² ⊗ ℂ²`. -/
abbrev TwoQubitOp := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The bit of the basis state `x` at coordinate `i` (`0` if `i ≥ n`; never used there). -/
def bit {n : ℕ} (x : Fin n → Fin 2) (i : ℕ) : Fin 2 :=
  if h : i < n then x ⟨i, h⟩ else 0

/-- `embed n h j = I_{2^{j−1}} ⊗ h ⊗ I_{2^{n−j−1}}`: `h` acting on the paper's qubits `j` and
`j + 1` (coordinates `j − 1` and `j`) and as the identity on every other qubit; used for
`1 ≤ j ≤ n − 1`. -/
def embed (n : ℕ) (h : TwoQubitOp) (j : ℕ) : QOp n :=
  fun x y =>
    if ∀ i : Fin n, i.val + 1 ≠ j → i.val + 1 ≠ j + 1 → x i = y i then
      h (bit x (j - 1), bit x j) (bit y (j - 1), bit y j)
    else 0

/-- The bonds `j ∈ {1, …, n − 1}` of the open chain of `n` qubits. -/
def bonds (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 (n - 1)

/-- A lattice Hamiltonian on `n` qubits, given by its two-qubit terms `h j` on the bonds
`j ∈ {1, …, n − 1}` (values at other `j` are never used). -/
structure LatticeHam (n : ℕ) where
  /-- the two-qubit term on bond `j` -/
  h : ℕ → TwoQubitOp

namespace LatticeHam

variable {n : ℕ}

/-- `H_{j,j+1}`. -/
def term (L : LatticeHam n) (j : ℕ) : QOp n :=
  embed n (L.h j) j

/-- `H = Σ_{j=1}^{n−1} H_{j,j+1}`. -/
def H (L : LatticeHam n) : QOp n :=
  ∑ j ∈ bonds n, L.term j

/-- `H_odd = H_{1,2} + H_{3,4} + ⋯ = Σ_{j odd, j ≤ n−1} H_{j,j+1}` (Eq. (1), Eq. (51)). -/
def Hodd (L : LatticeHam n) : QOp n :=
  ∑ j ∈ (bonds n).filter (fun j => j % 2 = 1), L.term j

/-- `H_even = H_{2,3} + H_{4,5} + ⋯ = Σ_{j even, j ≤ n−1} H_{j,j+1}` (Eq. (1), Eq. (51)). -/
def Heven (L : LatticeHam n) : QOp n :=
  ∑ j ∈ (bonds n).filter (fun j => j % 2 = 0), L.term j

/-- The standing assumptions of p. 1: every term is Hermitian and `max_j ‖H_{j,j+1}‖ ≤ 1`
(spectral norm; `‖I ⊗ h ⊗ I‖ = ‖h‖`). -/
def IsNormalized (L : LatticeHam n) : Prop :=
  ∀ j ∈ bonds n, (L.h j).IsHermitian ∧ ‖L.h j‖ ≤ 1

/-- A quantum circuit of two-qubit gates: the gate `(j, θ)` is `e^{−iθH_{j,j+1}}`; the list
is read left to right as an operator product (the head is the leftmost factor). -/
abbrev Circuit := List (ℕ × ℝ)

/-- The operator implemented by a circuit. -/
def evalCircuit (L : LatticeHam n) (c : Circuit) : QOp n :=
  (c.map fun g => U (L.term g.1) g.2).prod

end LatticeHam

open LatticeHam

/-- The layer `∏_{j odd} e^{−iθH_{j,j+1}}`, one gate per odd bond. -/
def oddLayer (n : ℕ) (θ : ℝ) : Circuit :=
  ((List.range' 1 (n - 1)).filter (fun j => j % 2 == 1)).map fun j => (j, θ)

/-- The layer `∏_{j even} e^{−iθH_{j,j+1}}`, one gate per even bond. -/
def evenLayer (n : ℕ) (θ : ℝ) : Circuit :=
  ((List.range' 1 (n - 1)).filter (fun j => j % 2 == 0)).map fun j => (j, θ)

/-- The circuit of `S₁(θ) = e^{−iθH_even} e^{−iθH_odd}` (Eq. (1)), written out gate by gate. -/
def circS1 (n : ℕ) (θ : ℝ) : Circuit :=
  evenLayer n θ ++ oddLayer n θ

/-- The circuit of `S₂(θ) = e^{−i(θ/2)H_odd} e^{−iθH_even} e^{−i(θ/2)H_odd}` (Eq. (2)). -/
def circS2 (n : ℕ) (θ : ℝ) : Circuit :=
  oddLayer n (θ / 2) ++ evenLayer n θ ++ oddLayer n (θ / 2)

/-- `circAux n m` is the circuit of `S_{2(m+1)}`, following the recursion (2) without merging
gates. -/
def circAux (n : ℕ) : ℕ → ℝ → Circuit
  | 0 => circS2 n
  | m + 1 => fun θ =>
      circAux n m (suzukiP (m + 2) * θ) ++ circAux n m (suzukiP (m + 2) * θ) ++
        circAux n m ((1 - 4 * suzukiP (m + 2)) * θ) ++
        circAux n m (suzukiP (m + 2) * θ) ++ circAux n m (suzukiP (m + 2) * θ)

/-- The circuit of `S_{2k}(θ)`, `k ≥ 1`. -/
def circS2k (n k : ℕ) (θ : ℝ) : Circuit :=
  circAux n (k - 1) θ

/-- `r` segments: the circuit `c` repeated `r` times (it implements `(evalCircuit c)^r`). -/
def repeatCircuit (c : Circuit) (r : ℕ) : Circuit :=
  (List.replicate r c).flatten

/-- The gate count of a circuit: its number of two-qubit gates `e^{−iθH_{j,j+1}}`. -/
def gateCount (c : Circuit) : ℕ :=
  c.length

end LatticeTrotter


