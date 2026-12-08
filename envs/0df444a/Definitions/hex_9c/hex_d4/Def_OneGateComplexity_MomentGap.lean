-- Prove2me | Definitions.hex_9c.hex_d4.Def_OneGateComplexity_MomentGap
-- name    : OneGateComplexity_MomentGap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:31.707325+00:00
-- url     : https://prove2.me/theorems/9cd42785-5c03-5fe0-b1ba-262cb6de412f
-- title:
--   Random walks on $U(N)$ with a uniform $k$-moment spectral gap
-- statement:
--   For a one-step law $\nu$ (a Borel probability measure on $U(N)$) and $k\ge1$, let $\rho_k(U)=U^{\otimes k}\otimes\overline U^{\otimes k}$ on $\mathcal H^{\otimes k}\otimes\overline{\mathcal H}^{\otimes k}$, $\mathcal H=(\mathbb C^2)^{\otimes n}$, $M_k=\mathbb E_\nu[\rho_k(G)]$ and $P_k=\mathbb E_{\mathrm{Haar}}[\rho_k(U)]$ (entrywise integrals; Haar is the normalized Haar measure on $U(N)$).
--
--   The walk has **spectral gap $\gamma$ uniformly for all $k$-th moments** if $\|M_k-P_k\|_{\mathrm{op}}\le1-\gamma$ for every $k\ge1$ (Appendix A, p. 22). The walk is $U_T=G_T\cdots G_1$ with $G_1,\dots,G_T$ i.i.d. of law $\nu$.
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Appendix A, p. 22

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory

namespace OneGateComplexity

/-!
# Random walks on `U(N)` with a uniform spectral gap for all moments

arXiv:2609.17457v1, Appendix A (p. 22).

* `ρ_k(U) = U^{⊗k} ⊗ Ū^{⊗k}` on `H^{⊗k} ⊗ H̄^{⊗k}`, `H = (ℂ²)^{⊗n}`, as a matrix indexed by pairs of
  words `(x, x')`, `x, x' : Fin k → Idx n`.
* For a one-step law `ν` (a Borel probability measure on `U(N)`), `M_k = E_ν[ρ_k(G)]` and
  `P_k = E_Haar[ρ_k(U)]` (entrywise integrals).
* `HasUniformMomentGap ν γ`: `‖M_k − P_k‖_op ≤ 1 − γ` for every `k ≥ 1` (the walk has spectral gap
  `γ` uniformly for all `k`-th moments).
* The walk: `G_1, …, G_T` i.i.d. with law `ν`, `U_T = G_T ⋯ G_1`.
-/

/-- `ρ_k(U) = U^{⊗k} ⊗ Ū^{⊗k}`: entry `((x, x'), (y, y')) = Π_i U_{x_i y_i} · Π_i conj(U_{x'_i y'_i})`. -/
def rhoK {n : ℕ} (k : ℕ) (U : Mat n) :
    Matrix ((Fin k → Idx n) × (Fin k → Idx n)) ((Fin k → Idx n) × (Fin k → Idx n)) ℂ :=
  fun a b => (∏ i, U (a.1 i) (b.1 i)) * ∏ i, star (U (a.2 i) (b.2 i))

/-- The `k`-th moment operator `E_ν[ρ_k(G)]` of a measure on `U(N)` (entrywise integral). -/
noncomputable def momentOp {n : ℕ} (ν : Measure (UN n)) (k : ℕ) :
    Matrix ((Fin k → Idx n) × (Fin k → Idx n)) ((Fin k → Idx n) × (Fin k → Idx n)) ℂ :=
  fun a b => ∫ U, rhoK k (U : Mat n) a b ∂ν

/-- The one-step law `ν` has spectral gap `γ` uniformly for all `k`-th moments:
`‖E_ν[ρ_k(G)] − E_Haar[ρ_k(U)]‖_op ≤ 1 − γ` for every `k ≥ 1`. -/
def HasUniformMomentGap {n : ℕ} (ν : Measure (UN n)) (γ : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    opNorm (momentOp ν k - momentOp (QAdvFew.PoQOracle.Supplement.haarU (Idx n)) k) ≤ 1 - γ

/-- Law of the steps `(G_1, …, G_T)` of the random walk: i.i.d. with law `ν`. -/
noncomputable def walkLaw {n : ℕ} (ν : Measure (UN n)) (T : ℕ) : Measure (Fin T → UN n) :=
  Measure.pi fun _ => ν

/-- `U_T = G_T ⋯ G_1`. -/
noncomputable def walkU {n T : ℕ} (ω : Fin T → UN n) : Mat n :=
  prefixProd (fun G : UN n => (G : Mat n)) ω T

end OneGateComplexity


