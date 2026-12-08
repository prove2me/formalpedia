-- Prove2me | Definitions.hex_68.hex_09.Def_BrandaoWitnessEnt_Distillation
-- name    : BrandaoWitnessEnt_Distillation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:05.97239+00:00
-- url     : https://prove2.me/theorems/68095eca-ea0d-5c4e-9907-d95b67f32305
-- title:
--   The distillable entanglement $E_D$ (asymptotic singlet rate under separable channels)
-- statement:
--   For a density operator $\rho$ on $\mathbb C^a\otimes\mathbb C^b$, $\rho^{\otimes k}$ is regrouped across $A^k:B^k$. A rate $R\ge0$ is **achievable** if there are trace-preserving separable channels $\Lambda_k$ from $\rho^{\otimes k}$ to $\mathbb C^{2^{\lfloor Rk\rfloor}}\otimes\mathbb C^{2^{\lfloor Rk\rfloor}}$ with singlet fidelity $\langle\Phi^+|\Lambda_k(\rho^{\otimes k})|\Phi^+\rangle\to1$. The **distillable entanglement** $E_D(\rho)$ is the supremum of the achievable rates (ebits per copy).
--
--   **Formalization Note** The paper does not define $E_D$; it cites [1] ("the maximum number of singlets that can be extracted by LOCC"). This is the standard asymptotic definition, with separable channels in place of LOCC. That gives a quantity at least the LOCC one, so an upper bound on it implies the paper's. The rate $0$ is achievable, and the achievable rates are bounded by $\log_2\min(|a|,|b|)$, so `sSup` takes no junk value.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, p. 1 (E_D, ref. [1]) and p. 12 (Proposition 9)

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_bf.hex_71.Def_BrandaoWitnessEnt_Teleportation

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# The distillable entanglement `E_D`

Brandão, arXiv:quant-ph/0503152v10, p. 1 ("the maximum number of singlets that can be extracted
by LOCC from ρ", ref. [1]) and p. 12 (Proposition 9).

`E_D(ρ)` is the supremum of the rates `R ≥ 0` for which there are trace-preserving separable
channels `Λ_k` (product Kraus operators; every LOCC protocol is one) from `k` copies of `ρ`,
regrouped as a bipartite state across `A^k : B^k`, to `ℂ^{2^{⌊Rk⌋}} ⊗ ℂ^{2^{⌊Rk⌋}}`, whose
singlet fidelity `⟨Φ⁺|Λ_k(ρ^{⊗k})|Φ⁺⟩` tends to `1`. Rates are in ebits (`⌊Rk⌋` maximally
entangled qubit pairs from `k` copies). The rate `0` is always achievable, and the set of rates
is bounded, so `sSup` is the supremum.
-/

/-- `ρ^{⊗k}` regrouped across `A^k : B^k`:
`⟨(x,y)|ρ^{⊗k}|(x',y')⟩ = ∏_i ⟨x_i,y_i|ρ|x'_i,y'_i⟩`. -/
def tensorPow {a b : Type*} (ρ : Matrix (a × b) (a × b) ℂ) (k : ℕ) :
    Matrix ((Fin k → a) × (Fin k → b)) ((Fin k → a) × (Fin k → b)) ℂ :=
  fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- The singlet fidelity `⟨Φ⁺_D|τ|Φ⁺_D⟩`. -/
noncomputable def singletFidelity (D : ℕ) (τ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : ℝ :=
  (star (maxEntVec D) ⬝ᵥ (τ *ᵥ maxEntVec D)).re

/-- `R` is an achievable distillation rate for `ρ`: trace-preserving separable channels
`Λ_k : ρ^{⊗k} ↦ ℂ^{2^{⌊Rk⌋}} ⊗ ℂ^{2^{⌊Rk⌋}}` with singlet fidelity tending to `1`. -/
def IsDistillableRate {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (R : ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (A : ∀ k : ℕ, Fin (N k) → Matrix (Fin (2 ^ ⌊R * k⌋₊)) (Fin k → a) ℂ)
    (B : ∀ k : ℕ, Fin (N k) → Matrix (Fin (2 ^ ⌊R * k⌋₊)) (Fin k → b) ℂ),
    (∀ k, IsSepChannel (A k) (B k)) ∧
      Tendsto (fun k : ℕ => singletFidelity _ (sepChannel (A k) (B k) (tensorPow ρ k)))
        atTop (𝓝 1)

/-- The distillable entanglement `E_D(ρ)`: the supremum of the achievable rates. -/
noncomputable def distillableEnt {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup {R : ℝ | 0 ≤ R ∧ IsDistillableRate ρ R}

end BrandaoWitnessEnt


