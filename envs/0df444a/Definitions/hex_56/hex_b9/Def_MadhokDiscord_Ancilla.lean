-- Prove2me | Definitions.hex_56.hex_b9.Def_MadhokDiscord_Ancilla
-- name    : MadhokDiscord_Ancilla
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.906098+00:00
-- url     : https://prove2.me/theorems/56b93b6e-2cd7-511e-a6bf-7b913ca7162d
-- title:
--   Ancilla model of an operation on $B$: $\rho_{ABC}=\rho_{AB}\otimes|0\rangle\langle0|$, $\rho'=(I\otimes U)\rho_{ABC}(I\otimes U)^\dagger$, marginals $\rho_{AB}$, $\rho_{AC}$
-- statement:
--   A tripartite state on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ is indexed by $A\times(B\times C)$, so it is also the bipartite state of $A|BC$.
--
--   * $\rho_{ABC}=\rho_{AB}\otimes|c_0\rangle\langle c_0|_C$: the ancilla $C$ in the pure basis state $|c_0\rangle$ (the paper's $|\mathbf 0\rangle$).
--   * $\rho'_{AB'C'}=(I_A\otimes U)\,\sigma\,(I_A\otimes U)^\dagger$ for a matrix $U$ on $B\otimes C$ (the paper's unitary interaction).
--   * $\sigma_{AB}=\mathrm{Tr}_C\sigma_{ABC}$ (discarding $C$) and $\sigma_{AC}=\mathrm{Tr}_B\sigma_{ABC}$.
--
--   **Formalization Note** Unitarity of $U$ is a hypothesis of the theorem that uses it, not part of the definition.
-- source:
--   Madhok, Datta, arXiv:1008.4135v2, p. 2 (ancilla model before Eq. (6); display after Eq. (4))

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open scoped ComplexConjugate Matrix

namespace MadhokDiscord

/-!
# Ancilla model of an operation on `B`, and marginals of a tripartite state

Madhok, Datta, arXiv:1008.4135v2, p. 2: "we assume C to initially be in a pure state |0⟩, and a
unitary interaction U between B and C. Letting primes denote the state of the system after U has
acted …"; and the display after Eq. (4), p. 2 (marginals ρ_AB, ρ_AC, ρ_C of a pure ρ_ABC).

A tripartite state of `A ⊗ B ⊗ C` is a matrix indexed by `A × (B × C)`, so that it is also the
bipartite state of `A | BC` (and `QAlgorithms.traceRight`, `DattaDiscord.mutualInfo`,
`condEntropy` apply to it with the bipartition `A | BC`).
-/

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- `ρ_ABC = ρ_AB ⊗ |0⟩⟨0|_C`, p. 2: the ancilla `C` adjoined in the pure basis state `|c₀⟩`
(the paper's `|0⟩`), as a state of `A | BC`. -/
def appendAncilla (ρ : Matrix (A × B) (A × B) ℂ) (c₀ : C) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.of fun x y => ρ (x.1, x.2.1) (y.1, y.2.1) * Matrix.single c₀ c₀ (1 : ℂ) x.2.2 y.2.2

/-- The primed state `ρ′_{AB′C′} = (I_A ⊗ U) σ (I_A ⊗ U)†`, p. 2, after a matrix `U` on `B ⊗ C`
(a unitary in the paper) has acted on a state `σ` of `A | BC`. -/
def applyOnBC (U : Matrix (B × C) (B × C) ℂ) (σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  Matrix.kronecker (1 : Matrix A A ℂ) U * σ * (Matrix.kronecker (1 : Matrix A A ℂ) U)ᴴ

/-- Discarding `C`: the marginal `σ_AB = Tr_C σ_ABC` on `A × B`. -/
def traceOutLast (σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun x y => ∑ c, σ (x.1, (x.2, c)) (y.1, (y.2, c))

/-- The marginal `σ_AC = Tr_B σ_ABC` on `A × C`. -/
def traceOutMiddle (σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun x y => ∑ b, σ (x.1, (b, x.2)) (y.1, (b, y.2))

/-! ### Sanity tests -/

/-- Discarding the ancilla of `ρ ⊗ |c₀⟩⟨c₀|` gives back `ρ`. -/
example (ρ : Matrix (A × B) (A × B) ℂ) (c₀ : C) : traceOutLast (appendAncilla ρ c₀) = ρ := by
  ext x y
  simp [traceOutLast, appendAncilla, Matrix.single_apply]

end MadhokDiscord


