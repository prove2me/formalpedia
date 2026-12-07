-- Prove2me | Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
-- name    : IncompatRoI_Robustness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:20.328667+00:00
-- url     : https://prove2.me/theorems/3e1d2dc1-b2be-5600-9ba3-49aedcd0a6e1
-- title:
--   Robustness of incompatibility $R$ (Definition 2, Eqs. (1), (2)), minimum total error $E$ (Definition 3), $\epsilon$, $I$ (Definition 4), disturbance $\delta$ and the HM expression
-- statement:
--   1. **Definition 2.** The generalized robustness of incompatibility of channels $\Lambda^{(i)}_{A\to B_i}$ is
--   $$R(\{\Lambda^{(i)}\}_{i=1}^n)=\min\Big\{r\ge0:\ \exists\,N^{(i)}\in\mathcal C(A\to B_i)\ \text{s.t.}\ \Big\{\tfrac{\Lambda^{(i)}+rN^{(i)}}{1+r}\Big\}_{i=1}^n\ \text{compatible}\Big\};$$
--   for a pair it is written $R(\Lambda,\Xi)$. For a channel–POVM pair (Eq. (1)) and a POVM pair (Eq. (2)),
--   $$R(\Lambda,E^X)=\min\Big\{r\ge0:\exists N\in\mathcal C(A\to B),N^X\in\mathcal M(A),\ \Big(\tfrac{\Lambda+rN}{1+r},\tfrac{E+rN^X}{1+r}\Big)\ \text{compatible}\Big\},$$
--   $$R(E^X,F^Y)=\min\Big\{r\ge0:\exists M^X,N^Y\in\mathcal M(A),\ \Big(\tfrac{E+rM}{1+r},\tfrac{F+rN}{1+r}\Big)\ \text{jointly measurable}\Big\}.$$
--   2. **Definition 3.** The minimum total error is $E(\{\Lambda^{(i)}\})=\min_{\Theta\in\mathcal C(A\to B_1\cdots B_n)}\sum_i\|\Lambda^{(i)}-\mathrm{Tr}_{B_{j\ne i}}\circ\Theta\|_\diamond$.
--   3. The error between POVMs with the same outcome set is $\epsilon(E,G)=\sum_x\|E^x-G^x\|$ (operator norm).
--   4. **Definition 4.** The robustness of measurement is $I(E)=\min\{r\ge0:\exists N^X\in\mathcal M(A),\ q_x\ge0,\ \sum_xq_x=1,\ (E^x+rN^x)/(1+r)=q_x1_A\ \forall x\}$.
--   5. The disturbance of a channel is $\delta(\Lambda_{A\to B})=\inf_{\mathcal R\in\mathcal C(B\to A)}\|\mathcal R\circ\Lambda-\mathrm{id}_A\|_\diamond$.
--   6. The Heinosaari–Miyadera expression (Eq. (11)) is $\frac1{16}\sup_{x\in X}(\|E^x\|+\|1_A-E^x\|-1)^2$.
--
--   The noise in every robustness ranges over all channels or all POVMs. These quantities are the subject of Theorems 1–3.
--
--   **Formalization Note** Each minimum or infimum is the real `sInf` of its feasible set (nonempty and bounded below by $0$ in every use); attainment is not part of the definition. Mixtures $(\Lambda+rN)/(1+r)$ are formed with complex scalars.
-- source:
--   arXiv:2605.11924v3, Definition 2 and Eqs. (1), (2) (p. 4), Definition 3 (p. 5), Theorem 2 (ϵ, p. 7), Definition 4 (p. 7), Theorem 3 (δ, p. 8), Eq. (11) (p. 8)

import Mathlib
import Definitions.hex_fe.hex_6e.Def_IncompatRoI_Basic

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-! # Robustness of incompatibility, minimum total error, POVM error, robustness of measurement,
disturbance, HM expression (arXiv:2605.11924v3, Definitions 2-4, Eq. (11), pp. 4-8)

Every quantity the paper writes as a `min` (or `inf`) is the real `sInf` of its feasible set.
Each feasible set is nonempty and bounded below by `0` in the settings where it is used (see the
docstrings), so `sInf` is never a junk value there; attainment is not asserted by the definition. -/

section Family

variable {A : Type} [Fintype A] [DecidableEq A]
variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- **Definition 2** (p. 4). The generalized robustness of incompatibility (RoI) of channels
`Λ^(i) : A → B_i`:
`R({Λ^(i)}) = min { r ≥ 0 : ∃ channels N^(i) : A → B_i, {(Λ^(i) + r N^(i))/(1+r)}_i compatible }`.
The noise channels `N^(i)` are arbitrary channels. For a family of channels (n ≥ 1) the set contains `r = n - 1`
(noise: replacement channels), so it is nonempty; it is bounded below by `0`. -/
noncomputable def RoI (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ N : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ),
    (∀ i, IsChannel (N i)) ∧
      Compatible (fun i => ((1 + (r : ℂ))⁻¹) • (Λ i + (r : ℂ) • N i))}

/-- **Definition 3** (p. 5). The minimum total error among all joint realizations:
`E({Λ^(i)}) = min_{Θ ∈ C(A → B_1⋯B_n)} Σ_i ‖Λ^(i) - Tr_{B_{j≠i}} ∘ Θ‖⋄`. -/
noncomputable def minTotalError
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) : ℝ :=
  sInf {e : ℝ | ∃ Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ,
    IsChannel Θ ∧ e = ∑ i, diamondNorm (Λ i - marginal i Θ)}

end Family

section Pairs

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **Eq. (1)** (p. 4). The RoI of a channel-POVM pair `(Λ_{A→B}, E^X_A)`:
`R(Λ, E) = min { r ≥ 0 : ∃ N ∈ C(A → B), N^X ∈ M(A),
((Λ + rN)/(1+r), (E + rN^X)/(1+r)) compatible }`. -/
noncomputable def RoIChannelPOVM {B X : Type} [Fintype B] [DecidableEq B] [Fintype X]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (E : X → Matrix A A ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ (N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : X → Matrix A A ℂ),
    IsChannel N ∧ IsPOVM M ∧
      ChannelPOVMCompatible (((1 + (r : ℂ))⁻¹) • (Λ + (r : ℂ) • N))
        (fun x => ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • M x))}

/-- **Eq. (2)** (p. 4). The RoI of a POVM pair `(E^X_A, F^Y_A)`:
`R(E, F) = min { r ≥ 0 : ∃ M^X, N^Y ∈ M(A), ((E + rM)/(1+r), (F + rN)/(1+r)) jointly measurable }`. -/
noncomputable def RoIPOVM {X Y : Type} [Fintype X] [Fintype Y]
    (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ (M : X → Matrix A A ℂ) (N : Y → Matrix A A ℂ),
    IsPOVM M ∧ IsPOVM N ∧
      JointlyMeasurable (fun x => ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • M x))
        (fun y => ((1 + (r : ℂ))⁻¹) • (F y + (r : ℂ) • N y))}

/-- The error between POVMs with the same outcome set (Theorem 2, p. 7), the `ℓ1`-type distance
`ϵ(E, G) = Σ_x ‖E^x - G^x‖` with the operator norm. -/
noncomputable def povmError {X : Type} [Fintype X] (E G : X → Matrix A A ℂ) : ℝ :=
  ∑ x, opNorm (E x - G x)

/-- **Definition 4** (p. 7). The robustness of measurement
`I(E) = min { r ≥ 0 : ∃ N^X ∈ M(A), q_x ≥ 0, Σ_x q_x = 1, (E^x + r N^x)/(1+r) = q_x 1_A ∀ x }`. -/
noncomputable def robMeas {X : Type} [Fintype X] (E : X → Matrix A A ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ (N : X → Matrix A A ℂ) (q : X → ℝ), IsPOVM N ∧ (∀ x, 0 ≤ q x) ∧
    ∑ x, q x = 1 ∧
      ∀ x, ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • N x) = ((q x : ℝ) : ℂ) • (1 : Matrix A A ℂ)}

/-- The disturbance of a channel (Theorem 3, p. 8):
`δ(Λ) = inf_{R ∈ C(B → A)} ‖R ∘ Λ - id_A‖⋄`. -/
noncomputable def disturbance {B : Type} [Fintype B] [DecidableEq B]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf {e : ℝ | ∃ R : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ, IsChannel R ∧
    e = diamondNorm (R.comp Λ - LinearMap.id)}

/-- The Heinosaari–Miyadera expression (Eq. (11), p. 8):
`(1/16) sup_{x ∈ X} (‖E^x‖ + ‖1_A - E^x‖ - 1)²` with the operator norm. -/
noncomputable def hmBound {X : Type} (E : X → Matrix A A ℂ) : ℝ :=
  (1 / 16 : ℝ) * ⨆ x, (opNorm (E x) + opNorm (1 - E x) - 1) ^ 2

end Pairs

end IncompatRoI


