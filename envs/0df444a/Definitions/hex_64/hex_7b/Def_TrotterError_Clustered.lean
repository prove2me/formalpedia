-- Prove2me | Definitions.hex_64.hex_7b.Def_TrotterError_Clustered
-- name    : TrotterError_Clustered
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:49.677903+00:00
-- url     : https://prove2.me/theorems/647be15c-afff-5ca8-926e-203e7d82a2b9
-- title:
--   Clustered Hamiltonians H = A + Σ_l H_l^(2) of (74)-(75), interaction strength h_B, and the summands −iA, −iH_l^(2)
-- statement:
--   A clustered Hamiltonian on qubits $V$ grouped into parties: $H=A+B=\sum_lH^{(1)}_l+\sum_lH^{(2)}_l$, each term Hermitian, $\|\cdot\|\le1$, acting only on the at most two qubits of its support; terms of $A$ act within one party, terms of $B$ on two qubits of different parties; every qubit lies in the support of at most $d'$ terms. $h_B=\sum_l\|H^{(2)}_l\|$. `gens` lists the summands $-iA,-iH^{(2)}_1,\dots$ of the decomposition (75) as generators of $e^{-itH}$.
--
--   **Formalization Note** 'Each qubit is interacted with at most a constant number $d'$ of qubits' is read as 'each qubit lies in the support of at most $d'$ terms', the property the proof uses ((251), p. 63).
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, (74)-(75) p. 27, (245) p. 62

import Definitions.hex_18.hex_4e.Def_TrotterError_Qubits

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # Clustered Hamiltonians (arXiv:1912.08854v3, (74)-(75) p. 27, (245) p. 62) -/

/-- A clustered Hamiltonian on the qubits `V`, grouped into parties by `party : V → P`
((74)/(245)): `H = A + B = Σ_l H^{(1)}_l + Σ_l H^{(2)}_l`, every term Hermitian of spectral norm at
most `1` and acting nontrivially only on the at most two qubits of its support `supp`; the terms of
`A` act on qubits of a single party, those of `B` on two qubits of different parties; each qubit
lies in the support of at most `d'` terms (reading of "each qubit is interacted with at most a
constant number `d'` of qubits"). -/
structure ClusteredHam (V P : Type) [Fintype V] [DecidableEq V] (d' : ℕ) where
  party : V → P
  /-- number of intra-party terms `H^{(1)}_l` -/
  L1 : ℕ
  /-- number of inter-party terms `H^{(2)}_l` -/
  L2 : ℕ
  H1 : Fin L1 → QOp V
  H2 : Fin L2 → QOp V
  supp1 : Fin L1 → Finset V
  supp2 : Fin L2 → Finset V
  herm1 : ∀ l, (H1 l).IsHermitian
  herm2 : ∀ l, (H2 l).IsHermitian
  norm1 : ∀ l, ‖H1 l‖ ≤ 1
  norm2 : ∀ l, ‖H2 l‖ ≤ 1
  acts1 : ∀ l, SupportedOn (supp1 l : Set V) (H1 l)
  acts2 : ∀ l, SupportedOn (supp2 l : Set V) (H2 l)
  card1 : ∀ l, (supp1 l).card ≤ 2
  /-- a term of `A` acts within one party -/
  intra : ∀ l, ∀ v ∈ supp1 l, ∀ w ∈ supp1 l, party v = party w
  /-- a term of `B` acts on two qubits of two different parties -/
  inter : ∀ l, ∃ v w, supp2 l = {v, w} ∧ party v ≠ party w
  /-- every qubit is in the support of at most `d'` terms -/
  degree : ∀ v, (Finset.univ.filter (fun l => v ∈ supp1 l)).card +
      (Finset.univ.filter (fun l => v ∈ supp2 l)).card ≤ d'

namespace ClusteredHam

variable {V P : Type} [Fintype V] [DecidableEq V] {d' : ℕ}

/-- `A = Σ_l H^{(1)}_l`. -/
def A (C : ClusteredHam V P d') : QOp V := ∑ l, C.H1 l

/-- `H = A + Σ_l H^{(2)}_l`. -/
def H (C : ClusteredHam V P d') : QOp V := C.A + ∑ l, C.H2 l

/-- The interaction strength `h_B = Σ_l ‖H^{(2)}_l‖`. -/
def hB (C : ClusteredHam V P d') : ℝ := ∑ l, ‖C.H2 l‖

/-- The summands of the decomposition (75), `H = A + Σ_l H^{(2)}_l`, as anti-Hermitian generators
of `e^{−itH}`: summand `0` is `−iA`, summand `l + 1` is `−iH^{(2)}_l`. -/
def gens (C : ClusteredHam V P d') : Fin (C.L2 + 1) → QOp V :=
  Fin.cons (-Complex.I • C.A) (fun l => -Complex.I • C.H2 l)

end ClusteredHam

end

end TrotterError


