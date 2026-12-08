-- Prove2me | Definitions.hex_2a.hex_ca.Def_GibbsBlockSep_Pinning
-- name    : GibbsBlockSep_Pinning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:42.03767+00:00
-- url     : https://prove2.me/theorems/2aca2f96-af3f-5689-b14e-1766bd1efea0
-- title:
--   Pauli weight on a prefix, restriction $P_{[k+1,n]}$, pinned product states (Lemmas C1, C2)
-- statement:
--   On an open chain of $n$ qubits, with a Pauli string $P=P_1\otimes\cdots\otimes P_n$ given by labels $p_i\in\{0,1,2,3\}$ ($0=\mathbb 1$):
--
--   * `pauliWeightPrefix p k` is its Pauli weight $q_k=\#\{j\le k:P_j\ne\mathbb 1\}$ on $[k]$.
--   * `tailLabels p k` gives the labels of $\mathbb 1_{[1,k]}\otimes P_{[k+1,n]}$.
--   * `pinnedProd k τ` is $(\tau_1\otimes\cdots\otimes\tau_k)\otimes\mathbb 1_{[k+1,n]}$.
--   * `pm` maps a Boolean to the sign $\pm1$.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma C1, p. 10; Lemma C2, p. 11

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- The Pauli weight on `[k] = {1, …, k}` of the Pauli string with labels `p` (label `0` is the
identity): `#{j ≤ k : P_j ≠ 1}` (Lemma C1). -/
def pauliWeightPrefix {n : ℕ} (p : Fin n → Fin 4) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < k ∧ p i ≠ 0)).card

/-- The labels of the restriction `P_{[k+1,n]}` of a Pauli string, as an operator on the whole chain:
the identity on sites `1, …, k`, the original factors on sites `k+1, …, n`. -/
def tailLabels {n : ℕ} (p : Fin n → Fin 4) (k : ℕ) : Fin n → Fin 4 :=
  fun i => if i.val < k then 0 else p i

/-- `ω ⊗ 1`, with `ω = τ_1 ⊗ ⋯ ⊗ τ_k` the product operator on the first `k` sites of the chain
(the values `τ i` with `i ≥ k` are not used). -/
def pinnedProd {n : ℕ} (k : ℕ) (τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  siteProd (fun i => if i.val < k then τ i else 1)

/-- The sign `±1` encoded by a Boolean (`true ↦ +1`, `false ↦ -1`). -/
def pm (b : Bool) : ℝ := if b then 1 else -1

end GibbsBlockSep


