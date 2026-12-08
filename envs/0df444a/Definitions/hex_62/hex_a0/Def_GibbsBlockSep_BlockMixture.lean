-- Prove2me | Definitions.hex_62.hex_a0.Def_GibbsBlockSep_BlockMixture
-- name    : GibbsBlockSep_BlockMixture
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:42.023567+00:00
-- url     : https://prove2.me/theorems/62a01741-d5ea-5119-9136-f90b0783742d
-- title:
--   Partitions of the ring into contiguous blocks, block-product pure states, entanglement depth and width
-- statement:
--   **Contiguous partitions** (Theorem 1). A `CycPartition N` is a partition of the ring into $q$ contiguous blocks. Block $s$ starts at label `start s` and has `len s ≥ 1` sites. The map $(s,t)\mapsto$ `start s + t` is a bijection onto the ring, so a block may wrap from site $N$ to site 1. `pureBlockProduct P ψ` is $\bigotimes_s|\psi_s\rangle\langle\psi_s|_{A_s}$, where each $\psi_s$ is a unit vector on the block's qubits in the block's cyclic order.
--
--   **Block-producible states** (Corollary 2). `IsBlockProducible ρ ok` says that $\rho=\sum_\mu p_\mu\bigotimes_{A\in\mathcal P_\mu}\sigma^{(\mu)}_A$. This is a finite convex mixture: each $\mathcal P_\mu$ partitions the ring into arbitrary site sets satisfying `ok`, and each $\sigma^{(\mu)}_A$ is a density matrix on $A$.
--
--   * **Entanglement depth $\le k$** (`DepthLE`): every block has at most $k$ qubits.
--   * **Entanglement width $\le k$** (`WidthLE`): every block lies in a cyclic interval of $k$ consecutive sites, i.e. its spatial extent is at most $k$.
--
--   The depth (width) is the least such $k$, so "depth $\le C$" means that `DepthLE ρ k` holds for some natural $k\le C$.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Theorem 1 and Corollary 2, p. 2

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_68.hex_04.Def_ThermalMPSChain_Entanglement
import Definitions.hex_cc.hex_09.Def_QuantumFunctionalEstimation_Master_Supplement_Testing
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- A partition of the ring of `N` qubits into `q` contiguous blocks (Theorem 1): block `s` is the
cyclic interval of `len s ≥ 1` sites starting at the site with label `start s`; its `t`th qubit
(`t = 0, …, len s - 1`, the block's own cyclic order) is the site with label `start s + t`. The map
`(s, t) ↦ start s + t` is a bijection onto the ring, so the blocks are nonempty, pairwise disjoint
and cover the ring (one block may wrap from site `N` to site `1`). -/
structure CycPartition (N : ℕ) [NeZero N] where
  q : ℕ
  start : Fin q → ℤ
  len : Fin q → ℕ
  len_pos : ∀ s, 0 < len s
  bij : Function.Bijective (fun p : (Σ s : Fin q, Fin (len s)) => siteOf N (start p.1 + p.2))

/-- The block product `⊗_{s=1}^q |ψ_s⟩⟨ψ_s|_{A_s}` of unit vectors `ψ_s` on the qubits of the blocks
`A_s` of a contiguous partition, each vector's qubits in the block's cyclic order. -/
def pureBlockProduct {N : ℕ} [NeZero N] (P : CycPartition N)
    (ψ : (s : Fin P.q) → QuantumFunctionalEstimation.Master.Supplement.UnitVector (Config (P.len s))) :
    Op N :=
  fun x y => ∏ s : Fin P.q,
    (ψ s).val (fun t => x (siteOf N (P.start s + t))) *
      star ((ψ s).val (fun t => y (siteOf N (P.start s + t))))

/-- The block-product operator `⊗_{A ∈ parts} σ_A` over the blocks of a partition of the ring
into arbitrary site sets, `σ_A` an operator on the qubits of `A`. -/
def blockProd {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (σ : (A : Finset (Fin N)) → Matrix (A → Fin 2) (A → Fin 2) ℂ) : Op N :=
  fun x y => ∏ A ∈ P.parts, σ A (fun i => x i) (fun i => y i)

/-- `ρ` is a mixture of block-product states whose blocks satisfy `ok`: `ρ = ∑_μ p_μ ⊗_{A} σ^{(μ)}_A`,
a finite convex combination, each `σ^{(μ)}_A` a density matrix on the block `A` of a partition of the
ring into site sets satisfying `ok` (Corollary 2). -/
def IsBlockProducible {N : ℕ} (ρ : Op N) (ok : Finset (Fin N) → Prop) : Prop :=
  ∃ (K : ℕ) (p : Fin K → ℝ) (P : Fin K → Finpartition (Finset.univ : Finset (Fin N)))
    (σ : Fin K → (A : Finset (Fin N)) → Matrix (A → Fin 2) (A → Fin 2) ℂ),
    (∀ μ, 0 ≤ p μ) ∧ ∑ μ, p μ = 1 ∧
    (∀ μ, ∀ A ∈ (P μ).parts, ok A ∧ (σ μ A).PosSemidef ∧ (σ μ A).trace = 1) ∧
    ρ = ∑ μ, ((p μ : ℝ) : ℂ) • blockProd (P μ) (σ μ)

/-- Entanglement depth at most `k` (p. 2): `ρ` is a mixture of block-product states whose blocks
contain at most `k` qubits. The entanglement depth is the least such `k`. -/
def DepthLE {N : ℕ} (ρ : Op N) (k : ℕ) : Prop := IsBlockProducible ρ (fun A => A.card ≤ k)

/-- Entanglement width at most `k` (p. 2): `ρ` is a mixture of block-product states whose blocks have
spatial extent at most `k`, i.e. each block lies in a cyclic interval of `k` consecutive sites.
The entanglement width is the least such `k`. -/
def WidthLE {N : ℕ} [NeZero N] (ρ : Op N) (k : ℕ) : Prop :=
  IsBlockProducible ρ (fun A => ∃ a : ℤ, A ⊆ cyc N a (a + k - 1))

end GibbsBlockSep


