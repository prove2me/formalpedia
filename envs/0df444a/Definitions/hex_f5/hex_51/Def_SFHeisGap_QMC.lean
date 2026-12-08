-- Prove2me | Definitions.hex_f5.hex_51.Def_SFHeisGap_QMC
-- name    : SFHeisGap_QMC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:40.246423+00:00
-- url     : https://prove2.me/theorems/f5511792-b845-5c47-8e5f-280280b3d111
-- title:
--   Quantum MaxCut Hamiltonian $H_{QMC}$, the singlet projector and $Y_A$
-- statement:
--   The singlet $|\Psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$ and its projector $|\Psi^-\rangle\langle\Psi^-|$ acting on a pair of qubits $i\ne j$; the Quantum MaxCut Hamiltonian $H_{QMC}=-\sum_{(i,j)\in E}J_{ij}|\Psi^-\rangle\langle\Psi^-|_{i,j}$ on a simple graph with edge weights $J_{ij}$ (each edge listed once, $i<j$); and $Y_A=\prod_{i\in A}Y_i$ for a vertex set $A$, given entrywise as the tensor product of $Y$ on $A$ and the identity elsewhere.
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Quantum MaxCut on bipartite graphs, p. 3

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

/-!
The Quantum MaxCut Hamiltonian and the operator `Y_A` (arXiv:2607.14401v1, p. 3).
-/

namespace SFHeisGap

noncomputable section

/-- A two-qubit operator `U` (rows and columns indexed by the bit pair `(x_i, x_j)`) acting on
qubits `i ≠ j`, identity on the other qubits. -/
def onPair {n : ℕ} (i j : Fin n) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => if (∀ k, k ≠ i → k ≠ j → x k = y k) then U (x i, x j) (y i, y j) else 0

/-- The singlet state `|Ψ⁻⟩ = (|01⟩ − |10⟩)/√2` of two qubits. -/
def singlet : Fin 2 × Fin 2 → ℂ := fun ab =>
  if ab = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ) else if ab = (1, 0) then -((Real.sqrt 2)⁻¹ : ℂ) else 0

/-- The projector `|Ψ⁻⟩⟨Ψ⁻|` onto the singlet state. -/
def singletProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ab cd => singlet ab * star (singlet cd)

open Classical in
/-- The Quantum MaxCut Hamiltonian `H_QMC = −∑_{(i,j) ∈ E} J_{ij} |Ψ⁻⟩⟨Ψ⁻|_{i,j}` on the graph `G`
with edge weights `J`; each edge `{i, j}` is listed once with `i < j` and weight `J i j` (the
singlet projector is symmetric under exchanging the two qubits). -/
def hQMC {n : ℕ} (G : SimpleGraph (Fin n)) (J : Fin n → Fin n → ℝ) : QOp n :=
  -∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2),
      (J p.1 p.2 : ℂ) • onPair p.1 p.2 singletProj

/-- `Y_A = ∏_{i ∈ A} Y_i`: Pauli `Y` on every qubit of `A`, identity elsewhere (the factors act on
distinct qubits and commute); `⟨x|Y_A|y⟩ = ∏_i (Y_{x_i y_i} if i ∈ A, δ_{x_i y_i} otherwise)`. -/
def yOn {n : ℕ} (A : Finset (Fin n)) : QOp n :=
  Matrix.of fun x y => ∏ i : Fin n, if i ∈ A then pauliY (x i) (y i) else (if x i = y i then 1 else 0)

end

end SFHeisGap


