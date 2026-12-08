-- Prove2me | Definitions.hex_d8.hex_c5.Def_BipartiteQS_Flower_GammaState
-- name    : BipartiteQS_Flower_GammaState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:10.06831+00:00
-- url     : https://prove2.me/theorems/d8c59578-79c3-508f-9184-a73948bda5ce
-- title:
--   Private gamma states of length m, γ = U(|ψ⟩⟨ψ| ⊗ ρ_{A′B′})U† with U = Σ|ij⟩⟨ij| ⊗ U_ij (Definition 3.2)
-- statement:
--   Let $|\psi\rangle=2^{-m/2}\sum_{i=1}^{2^m}|i\rangle|i\rangle$ be maximally entangled in dimension $2^m$ on key systems $A,B$, and let $A',B'$ be shield systems of arbitrary finite dimensions. A state of the form $\gamma_m^{ABA'B'}=U\big(|\psi\rangle\langle\psi|^{AB}\otimes\rho_{A'B'}\big)U^\dagger$ with $\rho_{A'B'}$ a state and $U=\sum_{i,j=1}^{2^m}|ij\rangle\langle ij|\otimes U^{A'B'}_{ij}$ for arbitrary unitaries $U_{ij}$ is a (private) gamma state of length $m$. Alice holds $AA'$ and Bob $BB'$; explicitly $\gamma_m=\sum_{i,j}2^{-m}|ii\rangle\langle jj|\otimes U_{ii}\rho_{A'B'}U_{jj}^\dagger$.
--
--   **Formalization Note** Shields have bases `Fin sa`, `Fin sb` for any `sa, sb ∈ ℕ` (a shield of dimension 0 admits no state, so it is excluded automatically). The key dimension is $2^m$ as on the page image (the text layer reads "2m").
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Definition 3.2, p. 97

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

/-!
# Private gamma states (Christandl 2006, Definition 3.2, p. 97)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, PDF page 124. Key systems `A`, `B` of dimension `2^m` with basis
`Fin (2^m)`, shields `A'`, `B'` with bases `Fin sa`, `Fin sb` (arbitrary finite dimensions).
Alice holds `AA'`, Bob holds `BB'`; the basis of `ABA'B'` is ordered
`(Fin (2^m) × Fin sa) × (Fin (2^m) × Fin sb)`.
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.Flower

open QAlgorithms

/-- The operator `U (|ψ⟩⟨ψ|^{AB} ⊗ ρ_{A'B'}) U†` of Definition 3.2 (p. 97), with
`|ψ⟩ = 2^{-m/2} Σ_i |i⟩|i⟩` and the twisting `U = Σ_{i,j} |ij⟩⟨ij| ⊗ U_{ij}^{A'B'}`:
its entry at `((i, s), (i', t)), ((j, s'), (j', t'))` is
`[i = i'] [j = j'] 2^{-m} (U_{ii} ρ U_{jj}†)_{(s,t),(s',t')}` (only the diagonal controls `U_{ii}`
act on the support of `|ψ⟩`). -/
def gammaMatrix {m sa sb : ℕ}
    (W : Fin (2 ^ m) → Fin (2 ^ m) → Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ)
    (σ : Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ) :
    Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ :=
  fun x y =>
    if x.1.1 = x.2.1 ∧ y.1.1 = y.2.1 then
      ((2 : ℂ) ^ m)⁻¹ * (W x.1.1 x.2.1 * σ * (W y.1.1 y.2.1)ᴴ) (x.1.2, x.2.2) (y.1.2, y.2.2)
    else 0

/-- Definition 3.2 (p. 97): `γ` is a (private) gamma state of length `m` (key dimension `2^m`)
with shields `Fin sa`, `Fin sb`: `γ = U (|ψ⟩⟨ψ| ⊗ ρ_{A'B'}) U†` for some state `ρ_{A'B'}` and
some unitaries `U_{ij}` on `A'B'`, `U = Σ_{ij} |ij⟩⟨ij| ⊗ U_{ij}`. -/
def IsGammaState {m sa sb : ℕ}
    (γ : Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ) : Prop :=
  ∃ W : Fin (2 ^ m) → Fin (2 ^ m) → Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ,
    (∀ i j, W i j ∈ Matrix.unitaryGroup (Fin sa × Fin sb) ℂ) ∧
    ∃ σ : Matrix (Fin sa × Fin sb) (Fin sa × Fin sb) ℂ, IsDensityMatrix σ ∧ γ = gammaMatrix W σ

end BipartiteQS.Flower


