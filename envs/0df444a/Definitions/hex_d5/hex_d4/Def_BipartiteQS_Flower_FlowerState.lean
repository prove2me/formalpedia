-- Prove2me | Definitions.hex_d5.hex_d4.Def_BipartiteQS_Flower_FlowerState
-- name    : BipartiteQS_Flower_FlowerState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:08:39.828605+00:00
-- url     : https://prove2.me/theorems/d5d4a8dd-5b8f-546d-bc16-96a7462df4ea
-- title:
--   Flower states ρ^{AA′BB′} of (4.7), the reduced state ρ^{ABB′}, and property Non Lock for E_sq (Table 3.2)
-- statement:
--   Let $U$ be a matrix on $\mathbb C^G$, $d=|G|$, $U_0=\mathbb 1$, $U_1=U$. The flower state $\rho^{AA'BB'}$ is the reduced state on $AA'BB'$ of $|\Psi\rangle=(2d)^{-1/2}\sum_{i\in G,\,j\in\{0,1\}}|i\rangle_A|j\rangle_{A'}|i\rangle_B|j\rangle_{B'}U_j|i\rangle_C$ (4.7), a bipartite state with Alice holding $AA'$ and Bob $BB'$; $\rho^{ABB'}=\operatorname{Tr}_{A'}\rho^{AA'BB'}$ with Alice holding $A$. Property Non Lock (Table 3.2, p. 103) for squashed entanglement: there is $c\ge0$ such that for all states $\rho^{AA'B}$ on finite-dimensional systems, $E_{sq}(\rho^{AA'B})\le E_{sq}(\rho^{AB})+c\log\operatorname{Rank}\rho^{A'}$, the cut being $AA'|B$ on the left and $A|B$ on the right.
--
--   **Formalization Note** Registers are ordered $((A,A'),(B,B')),C$; finite-dimensional systems are finite types (in `Type`).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 4.24 (4.7), p. 146; Table 3.2, p. 103

import Mathlib
import Definitions.hex_0f.hex_55.Def_QAlgorithms_Papers_Independent_Dependency50_P19
import Definitions.hex_05.hex_46.Def_BipartiteQS_Flower_AccessibleInfo

/-!
# Flower states and property Non Lock (Christandl 2006, (4.7) p. 146; Table 3.2 p. 103)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1. Squashed entanglement (Definition 4.1, p. 131) is the published
`QAlgorithms.Papers.Independent.Dependency50.P19.squashed`: the infimum of `½ I(A;B|E)` (bits)
over all extensions `ρ_{ABE}` with `E = Fin e`, `e ≥ 1` unbounded. Registers are ordered
`((A, A'), (B, B'))`, then the purifying system `C`.
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.Flower

open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P19 (squashed)

/-- The purification (4.7), p. 146:
`|Ψ⟩ = (2d)^{-1/2} Σ_{i ∈ G, j ∈ {0,1}} |i⟩_A |j⟩_{A'} |i⟩_B |j⟩_{B'} U_j|i⟩_C`,
`U_0 = 𝟙`, `U_1 = U`, `d = |G|`. Coordinates: `((a, a'), (b, b')), c ↦
[a = b ∧ a' = b'] (U_{a'})_{c a} / √(2d)`. -/
def flowerVector {G : Type} [Fintype G] [DecidableEq G] (U : Matrix G G ℂ) :
    EuclideanSpace ℂ (((G × Fin 2) × (G × Fin 2)) × G) :=
  WithLp.toLp 2 fun x =>
    if x.1.1.1 = x.1.2.1 ∧ x.1.1.2 = x.1.2.2 then
      unitaryJ U x.1.1.2 x.2 x.1.1.1 / ((Real.sqrt (2 * Fintype.card G) : ℝ) : ℂ)
    else 0

/-- The flower state `ρ^{AA'BB'} = Tr_C |Ψ⟩⟨Ψ|` (Proposition 4.24, p. 146), as a bipartite
state with Alice holding `AA'` and Bob holding `BB'`. -/
def flowerState {G : Type} [Fintype G] [DecidableEq G] (U : Matrix G G ℂ) :
    Matrix ((G × Fin 2) × (G × Fin 2)) ((G × Fin 2) × (G × Fin 2)) ℂ :=
  traceRight (pureDensity (flowerVector U))

/-- `ρ^{ABB'} = Tr_{A'} ρ^{AA'BB'}` (Proposition 4.24, p. 146): Alice holds `A`, Bob `BB'`. -/
def flowerReduced {G : Type} [Fintype G] [DecidableEq G] (U : Matrix G G ℂ) :
    Matrix (G × (G × Fin 2)) (G × (G × Fin 2)) ℂ :=
  fun x y => ∑ a' : Fin 2, flowerState U ((x.1, a'), x.2) ((y.1, a'), y.2)

/-- `ρ^{AB} = Tr_{A'} ρ^{AA'B}` for a state with Alice holding `AA'`. -/
def discardA' {A A' B : Type} [Fintype A'] (ρ : Matrix ((A × A') × B) ((A × A') × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  fun x y => ∑ a' : A', ρ ((x.1, a'), x.2) ((y.1, a'), y.2)

/-- `ρ^{A'}`, the reduced state of `ρ^{AA'B}` on `A'`. -/
def marginalA' {A A' B : Type} [Fintype A] [Fintype B]
    (ρ : Matrix ((A × A') × B) ((A × A') × B) ℂ) : Matrix A' A' ℂ :=
  traceLeft (traceRight ρ)

/-- Property **Non Lock** (Table 3.2, p. 103) for squashed entanglement: there is `c ≥ 0`
such that for all states `ρ^{AA'B}` (on finite-dimensional systems, cut `AA' | B`),
`E_sq(ρ^{AA'B}) ≤ E_sq(ρ^{AB}) + c log Rank ρ^{A'}`. -/
def SquashedNonLock : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ (A A' B : Type) [Fintype A] [Fintype A'] [Fintype B]
    [DecidableEq A] [DecidableEq A'] [DecidableEq B]
    (ρ : Matrix ((A × A') × B) ((A × A') × B) ℂ), IsDensityMatrix ρ →
      squashed ρ ≤ squashed (discardA' ρ) + c * Real.logb 2 ((marginalA' ρ).rank : ℝ)

end BipartiteQS.Flower


