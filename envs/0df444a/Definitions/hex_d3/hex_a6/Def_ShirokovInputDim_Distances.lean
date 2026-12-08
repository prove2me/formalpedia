-- Prove2me | Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances
-- name    : ShirokovInputDim_Distances
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:07.140048+00:00
-- url     : https://prove2.me/theorems/d3a681ac-3129-5d77-bdd3-dbfc8ebdb13d
-- title:
--   Stinespring isometries, the Bures distance $\beta(\Phi,\Psi)$, the diamond norm and the operator norm of $\Phi-\Psi$
-- statement:
--   Let $\Phi,\Psi:A\to B$ be channels.
--
--   1. **Stinespring isometry.** An isometry $V:H_A\to H_B\otimes H_E$ with $\Phi(\rho)=\operatorname{Tr}_E V\rho V^*$ (1).
--   2. **Bures distance.** $\beta(\Phi,\Psi)=\inf\|V_\Phi-V_\Psi\|$ over all common Stinespring representations, i.e. every separable environment $E$ and every pair of Stinespring isometries $V_\Phi,V_\Psi$ into the same $H_B\otimes H_E$ (3).
--   3. **Diamond norm.** $\|\Phi-\Psi\|_\diamond=\sup\|(\Phi-\Psi)\otimes\mathrm{Id}_R(\rho)\|_1$ over trace-class $\rho$ on $H_A\otimes H_R$ with $\|\rho\|_1=1$; the reference system $R$ is a copy of $A$.
--   4. **Operator norm.** $\|\Phi-\Psi\|=\sup\|(\Phi-\Psi)(X)\|_1$ over trace-class $X$ with $\|X\|_1\le1$ (footnote 3, p. 8).
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, (1), (3), pp. 2-3; footnote 3, p. 8

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01

/-!
# Stinespring isometries, the Bures distance, the diamond norm and the operator norm of a map

Shirokov, arXiv:1604.00568v1, Section 1, pp. 2-3, (1), (3); p. 8, footnote 3.

* `IsStinespring Φ V`: `Φ(ρ) = Tr_E VρV*` for the isometry `V : H_A → H_B ⊗ H_E` (1).
* `bures Φ Ψ = β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖` over all common Stinespring representations (3): every
  separable environment `E = ℓ²(E)` (countable label type `E`) and every pair of Stinespring
  isometries of `Φ` and `Ψ` into the same `H_B ⊗ H_E`; `‖·‖` is the operator norm.
  The value lies in `[0, 2]` for every pair of channels (Stinespring's theorem gives a separable
  common environment), so its `toReal` is the paper's number.
* `diamondDist Φ Ψ = ‖Φ − Ψ‖⋄ = sup ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁` over trace-class `ρ` on `H_A ⊗ H_R` with
  `‖ρ‖₁ = 1` (p. 3), with the reference system `R` a copy of `A`.
* `traceNormOpDist Φ Ψ = ‖Φ − Ψ‖`, the operator norm of `Φ − Ψ : T(H_A) → T(H_B)` for the trace
  norm (p. 8, footnote 3): `sup ‖(Φ − Ψ)(X)‖₁` over trace-class `X` with `‖X‖₁ ≤ 1`.
-/

noncomputable section

open scoped ENNReal NNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass traceSize tensorApply)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel boundedConjugation traceSecond)

/-- `V : H_A → H_B ⊗ H_E` is a Stinespring isometry of `Φ`: `Φ(ρ) = Tr_E VρV*` for every state
`ρ` (p. 2, (1)); by linearity this is the representation on all of `T(H_A)`. -/
def IsStinespring {A B E : Type} (Φ : Channel A B) (V : Hilbert A →ₗᵢ[ℂ] Hilbert (B × E)) :
    Prop :=
  ∀ ρ : State A, Φ.val ρ.coefficients =
    traceSecond (boundedConjugation V.toContinuousLinearMap ρ.coefficients)

/-- The Bures distance `β(Φ, Ψ) = inf ‖V_Φ − V_Ψ‖` over all common Stinespring representations
`Φ(ρ) = Tr_E V_Φ ρ V_Φ*`, `Ψ(ρ) = Tr_E V_Ψ ρ V_Ψ*` with one separable environment `E` (p. 3, (3)). -/
def bures {A B : Type} (Φ Ψ : Channel A B) : ℝ≥0∞ :=
  ⨅ (E : Type) (_ : Countable E) (V : Hilbert A →ₗᵢ[ℂ] Hilbert (B × E))
    (W : Hilbert A →ₗᵢ[ℂ] Hilbert (B × E)) (_ : IsStinespring Φ V) (_ : IsStinespring Ψ W),
    ((‖V.toContinuousLinearMap - W.toContinuousLinearMap‖₊ : ℝ≥0) : ℝ≥0∞)

/-- The diamond norm `‖Φ − Ψ‖⋄ = sup_{ρ ∈ T(H_{AR}), ‖ρ‖₁ = 1} ‖(Φ − Ψ) ⊗ Id_R(ρ)‖₁` (p. 3), with the
reference system `R` a copy of `A`. -/
def diamondDist {A B : Type} (Φ Ψ : Matrix A A ℂ → Matrix B B ℂ) : ℝ≥0∞ :=
  ⨆ X : {X : Matrix (A × A) (A × A) ℂ // IsTraceClass X ∧ traceSize X = 1},
    traceSize (tensorApply (fun Y => Φ Y - Ψ Y) X.val)

/-- The operator norm `‖Φ − Ψ‖` of the map `Φ − Ψ : T(H_A) → T(H_B)`, both spaces with the trace
norm (p. 8, footnote 3). -/
def traceNormOpDist {A B : Type} (Φ Ψ : Matrix A A ℂ → Matrix B B ℂ) : ℝ≥0∞ :=
  ⨆ X : {X : Matrix A A ℂ // IsTraceClass X ∧ traceSize X ≤ 1}, traceSize (Φ X.val - Ψ X.val)

end ShirokovInputDim


