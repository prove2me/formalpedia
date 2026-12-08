-- Prove2me | Definitions.hex_7a.hex_9f.Def_RedundancyFreeHam_Correlation
-- name    : RedundancyFreeHam_Correlation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:38.285637+00:00
-- url     : https://prove2.me/theorems/7a9f5cfb-309d-5757-beef-900512bfddef
-- title:
--   Thermofield double of the canonical realization, buffer width, crossing terms $\partial(A:B)$
-- statement:
--   For a graph $G$ on $m$ vertices with couplings $J$, take two copies $L,R$ of the $m$ qubits of the canonical realization and set $O_{i,L}=O_i\otimes I$. The thermofield double is the normalized vector $(e^{-\beta H/2}\otimes I)\Psi_{\rm ME}$, $\Psi_{\rm ME}=2^{-m/2}\sum_z|z\rangle_L|z\rangle_R$, and expectations are taken in it. Let $A$ be the support of $O_i$, $C$ a set of sites and $B$ the remaining sites. The **buffer has width** $\ell$ if every path in $G$ from $A$ to $C$ contains at least $\ell$ intermediate vertices in $B$. A region includes its sites in both copies.
--
--   For a system $A\otimes B$ and terms $O_i$, the **crossing terms** $\partial(A:B)$ are the terms supported neither inside $A$ nor inside $B$, i.e. not of the form $M\otimes I$ or $I\otimes M$.
--
--   **Formalization Note** Paths are walks without repeated vertices; vertices of $A$ or $C$ on a path are not counted.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section V A, Lemma 3, p. 17; Section V C, Eqs. (66)-(67), pp. 19-20

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix
open scoped Kronecker

namespace RedundancyFreeHam

/-!
# Thermofield-double correlations (Lemma 3) and crossing terms (Eq. (67))

arXiv:2610.03697v1, Section V A, Lemma 3, p. 17; Section V C, Eqs. (66)–(67), pp. 19–20.

* The canonical realization (Eq. (2)) of a graph `G` on `Fin m` with couplings `J`; two copies
  `L`, `R` of its `m` qubits form the qubit set `Fin m ⊕ Fin m` (`L = inl`, `R = inr`).
  `O_{i,L} = O_i ⊗ I`, `H_L = Σ_j J_j O_{j,L}`.
* The thermofield double `(e^{−βH/2} ⊗ I) Ψ_ME`, `Ψ_ME = 2^{−m/2} Σ_z |z⟩_L |z⟩_R`; expectations
  `⟨X⟩ = ⟨ψ, Xψ⟩/⟨ψ, ψ⟩` are in the normalized state.
* `A = supp O_i` in the canonical realization; `C` a set of sites, `B` the remaining sites; the
  buffer has width `ℓ` if every path in `G` from `A` to `C` has at least `ℓ` intermediate vertices in
  `B` (`BufferWidth`). A region includes its sites in both copies.
* For a bipartite system `A ⊗ B`, the crossing terms `∂(A:B)` are those not of the form
  `M ⊗ I` (supported in `A`) nor `I ⊗ M` (supported in `B`).
-/

/-- A Pauli string on `m` qubits placed on the left copy. -/
def leftString {m : ℕ} (P : Fin m → Fin 4) : Fin m ⊕ Fin m → Fin 4
  | Sum.inl q => P q
  | Sum.inr _ => 0

/-- `H_L = Σ_j J_j O_{j,L}` for the canonical realization. -/
def canonHamL {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (J : Fin m → ℝ) :
    Matrix (QBasis (Fin m ⊕ Fin m)) (QBasis (Fin m ⊕ Fin m)) ℂ :=
  hamiltonian J (fun j => pauliString (leftString (canonicalString G j)))

/-- `Ψ_ME = 2^{−m/2} Σ_z |z⟩_L |z⟩_R`. -/
noncomputable def psiME (m : ℕ) : QBasis (Fin m ⊕ Fin m) → ℂ :=
  fun x => if (∀ q, x (Sum.inl q) = x (Sum.inr q)) then ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ)⁻¹
    else 0

/-- The (unnormalized) thermofield double `(e^{−βH/2} ⊗ I) Ψ_ME`. -/
noncomputable def canonTFD {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (J : Fin m → ℝ) (β : ℝ) : QBasis (Fin m ⊕ Fin m) → ℂ :=
  NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • canonHamL G J) *ᵥ psiME m

/-- Expectation in the normalized vector state `ψ/‖ψ‖`. -/
noncomputable def vecExpect {κ : Type*} [Fintype κ] (ψ : κ → ℂ) (X : Matrix κ κ ℂ) : ℂ :=
  (star ψ ⬝ᵥ (X *ᵥ ψ)) / (star ψ ⬝ᵥ ψ)

/-- `A = supp O_i` in the canonical realization: `i` and its smaller neighbours. -/
def canonSupport {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (i : Fin m) :
    Finset (Fin m) :=
  Finset.univ.filter (fun q => canonicalString G i q ≠ 0)

/-- Buffer of width `ℓ` between `A` and `C`: every path from `A` to `C` has at least `ℓ` vertices
outside `A ∪ C` (i.e. in `B`). -/
def BufferWidth {m : ℕ} (G : SimpleGraph (Fin m)) (A C : Finset (Fin m)) (ℓ : ℕ) : Prop :=
  ∀ a ∈ A, ∀ c ∈ C, ∀ p : G.Walk a c, p.IsPath →
    ℓ ≤ (p.support.filter (fun v => decide (v ∉ A ∧ v ∉ C))).length

/-- The sites of `C` in both copies. -/
def bothCopies {m : ℕ} (C : Finset (Fin m)) : Set (Fin m ⊕ Fin m) :=
  Sum.inl '' (C : Set (Fin m)) ∪ Sum.inr '' (C : Set (Fin m))

open Classical in
/-- The crossing terms `∂(A:B)`: terms neither of the form `M ⊗ I` nor `I ⊗ M`. -/
noncomputable def crossingTerms {ι α β : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (O : ι → Matrix (α × β) (α × β) ℂ) : Finset ι :=
  Finset.univ.filter (fun i =>
    ¬ (∃ M : Matrix α α ℂ, O i = M ⊗ₖ (1 : Matrix β β ℂ)) ∧
      ¬ (∃ M : Matrix β β ℂ, O i = (1 : Matrix α α ℂ) ⊗ₖ M))

end RedundancyFreeHam


