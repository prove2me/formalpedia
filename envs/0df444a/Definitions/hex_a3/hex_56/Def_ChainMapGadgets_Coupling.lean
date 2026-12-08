-- Prove2me | Definitions.hex_a3.hex_56.Def_ChainMapGadgets_Coupling
-- name    : ChainMapGadgets_Coupling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:34.660918+00:00
-- url     : https://prove2.me/theorems/a356009d-1f9a-5003-af52-bc13ef40ec24
-- title:
--   Interaction graph $G_{\gamma_1}$, degrees $\Delta_A,\Delta_B,\Delta$ and the minimum schedule depth of $U_{\gamma_1}$
-- statement:
--   For $\gamma_1\in\mathbb F_2^{n_A\times n_B}$, $U_{\gamma_1}$ is the product of the gates $\mathrm{CNOT}_{a_i\to b_j}$ over the pairs with $(\gamma_1)_{ij}=1$ (28). The bipartite interaction graph has edge set $E_{\gamma_1}=\{(a_i,b_j)\mid(\gamma_1)_{ij}=1\}$ (50). The degrees are $\Delta_A(\gamma_1)=\max_i\sum_j(\gamma_1)_{ij}$ and $\Delta_B(\gamma_1)=\max_j\sum_i(\gamma_1)_{ij}$ (51), the sums taken in $\mathbb N$ (numbers of ones in a row or column; a maximum over no rows is $0$), and $\Delta(\gamma_1)=\max\{\Delta_A,\Delta_B\}$ (52).
--
--   A **schedule** of $U_{\gamma_1}$ in $k$ time steps assigns a time step in $\{0,\dots,k-1\}$ to each gate (edge) so that two distinct gates sharing a qubit get different time steps; equivalently a partition of $E_{\gamma_1}$ into $k$ matchings (p. 12). The **minimum depth** of $U_{\gamma_1}$ is the least such $k$.
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 4.1, Eq. (28), p. 8; Section 6.1, Eqs. (50)-(52), p. 12

import Mathlib

set_option autoImplicit false

namespace ChainMapGadgets

/-! The bipartite interaction graph of a coupling and the depth of its CNOT schedules
(arXiv:2607.02482v1, Section 4.1 Eq. (28) p. 8, Section 6.1 Eqs. (50)-(52) p. 12).
`U_γ₁` is the product of the gates `CNOT_{a_i → b_j}` over the pairs with `(γ₁)_{ij} = 1`;
two gates can run in parallel iff they share no qubit, so a schedule of `U_γ₁` is a partition of
the edge set into matchings and its depth is the number of matchings (p. 12). -/

/-- The edge set `E_γ₁ = {(a_i, b_j) | (γ₁)_{ij} = 1}` of the bipartite interaction graph
`G_γ₁ = (V_A ⊔ V_B, E_γ₁)` (Eq. (50)); qubit `a_i` of code A is `i : Fin nA`, qubit `b_j` of code
B is `j : Fin nB`. Each edge is one gate `CNOT_{a_i → b_j}` of `U_γ₁` (Eq. (28)). -/
def edgeSet {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) : Finset (Fin nA × Fin nB) :=
  Finset.univ.filter fun e => γ1 e.1 e.2 = 1

/-- Row degree `Σ_j (γ₁)_{ij}` of qubit `a_i`, the sum taken in `ℕ` (number of `j` with
`(γ₁)_{ij} = 1`). -/
def rowDeg {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) (i : Fin nA) : ℕ :=
  (Finset.univ.filter fun j => γ1 i j = 1).card

/-- Column degree `Σ_i (γ₁)_{ij}` of qubit `b_j`, the sum taken in `ℕ`. -/
def colDeg {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) (j : Fin nB) : ℕ :=
  (Finset.univ.filter fun i => γ1 i j = 1).card

/-- `Δ_A(γ₁) = max_{i ∈ V_A} Σ_j (γ₁)_{ij}` (Eq. (51)); `0` when `nA = 0`. -/
def DeltaA {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) : ℕ :=
  Finset.univ.sup (rowDeg γ1)

/-- `Δ_B(γ₁) = max_{j ∈ V_B} Σ_i (γ₁)_{ij}` (Eq. (51)); `0` when `nB = 0`. -/
def DeltaB {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) : ℕ :=
  Finset.univ.sup (colDeg γ1)

/-- The maximum degree `Δ(γ₁) := max{Δ_A(γ₁), Δ_B(γ₁)}` (Eq. (52)). -/
def maxDegree {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) : ℕ :=
  max (DeltaA γ1) (DeltaB γ1)

/-- A schedule of `U_γ₁` in `k` time steps: an assignment `c` of a time step `c e : Fin k` to every
gate `e ∈ E_γ₁` such that two distinct gates sharing a qubit (same control `a_i` or same target
`b_j`) get different time steps. Equivalently, a partition of `E_γ₁` into `k` matchings
`c⁻¹(s)`, `s < k` (p. 12). -/
def IsSchedule {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) (k : ℕ)
    (c : {e // e ∈ edgeSet γ1} → Fin k) : Prop :=
  ∀ e e' : {e // e ∈ edgeSet γ1}, e ≠ e' → (e.1.1 = e'.1.1 ∨ e.1.2 = e'.1.2) → c e ≠ c e'

/-- The minimum depth of `U_γ₁`: the least number of time steps of a schedule of its gates. The
set is nonempty (one gate per step, `k = |E_γ₁|`), so `sInf` is its minimum; it is `0` exactly when
`E_γ₁ = ∅`. -/
noncomputable def minDepth {nA nB : ℕ} (γ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ c : {e // e ∈ edgeSet γ1} → Fin k, IsSchedule γ1 k c}

end ChainMapGadgets


