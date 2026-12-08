-- Prove2me | Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum
-- name    : ProductStateApprox_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:34.162525+00:00
-- url     : https://prove2.me/theorems/f7e18136-36e6-5453-9fe8-e64a01ac68d9
-- title:
--   States, marginals, trace norm, entropies (nats), (conditional, multipartite) mutual information, channels, measurements, separable states
-- statement:
--   Objects of Section 1.2, Eq. (18) and Section 3.2.
--
--   * A finite-dimensional system is $\mathbb C^\iota$ for a finite set $\iota$; a multipartite system has sites $v\in V$ with local spaces $\mathbb C^{Q_v}$, and its operators are matrices indexed by configurations $x=(x_v)_{v}$. The register of $n$ qudits is $V=[n]$, $Q_v=[d]$, i.e. $(\mathbb C^d)^{\otimes n}$.
--   * A **state** is a positive semidefinite matrix of unit trace; a probability vector has nonnegative entries summing to $1$.
--   * The **trace norm** is $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$.
--   * **Marginals** are partial traces: $\rho^{S}$ on a set of sites $S$, $\rho^{Q_i}$ on one site, $\rho^{Q_{i_1}\dots Q_{i_k}}$ on an ordered tuple of distinct sites; $\operatorname{tr}_B$, $\operatorname{tr}_A$ and the $AC$, $BC$, $C$ marginals of a tripartite state.
--   * $S(\rho)=-\operatorname{tr}\rho\ln\rho$ in **nats** (the published `FuchsThesis.Holevo.vnEntropy`). $I(A:B)=S(A)+S(B)-S(AB)$, $I(A:B|C)=S(AC)+S(BC)-S(ABC)-S(C)$; the multipartite mutual information $I(Q_1:\dots:Q_k)=\sum_iS(Q_i)-S(Q_1\dots Q_k)$ (23).
--   * For a quantum-classical state $\sum_rp_r\rho_r\otimes|r\rangle\langle r|_R$: the conditional multipartite mutual information $I(Q_1:\dots:Q_k|R)=\sum_rp_rI(Q_1:\dots:Q_k)_{\rho_r}$ (24), and the Section 1.2 conditional mutual information $I(Q_A:Q_B|R)$ of this state for sets of sites $A,B$.
--   * A channel is given by Kraus operators $\Lambda(X)=\sum_lK_lXK_l^\dagger$, $\sum_lK_l^\dagger K_l=I$; `localChannel` applies one channel to each site, $\Lambda_1\otimes\dots\otimes\Lambda_k$.
--   * A finite POVM $\{M_x\}$ ($M_x\ge0$, $\sum_xM_x=I$) gives the **measurement channel** $\Lambda(\rho)=\sum_x\operatorname{tr}(M_x\rho)|x\rangle\langle x|$ (18); $(\Lambda_1\otimes\Lambda_2)(\rho)$, $(\mathrm{id}\otimes\Lambda_2)(\rho)$ and $\Lambda^{\otimes k}$ on $(\mathbb C^d)^{\otimes k}$.
--   * For the qudit register: the operator $E=(M_{x_1}\otimes\dots\otimes M_{x_m})_{Q_{\vec j}}\otimes I$ of the outcomes $\vec x$ of $\Lambda^{\otimes m}$ on the qudits $\vec j$, their probability $\operatorname{tr}(E\rho)$, and the **post-measurement state** $\sqrt E\rho\sqrt E/\operatorname{tr}(E\rho)$ (its marginals on the unmeasured qudits are those of $\rho_{\vec j,\vec x}$ of Theorem 17); an operator on a set of qudits tensored with the identity.
--   * A **globally separable** state is $\sigma=\sum_zp_z\sigma_z^{Q_1}\otimes\dots\otimes\sigma_z^{Q_n}$, and a state **separable with respect to a partition** $V_1:\dots:V_m$ is $\sum_zp_z\sigma_z^{V_1}\otimes\dots\otimes\sigma_z^{V_m}$ (p. 5), with a probability distribution $(p_z)$ over finitely many $z$ and (possibly mixed) local states.
--
--   **Formalization Note** The trace norm uses the continuous functional calculus `cfc Real.sqrt` on the Hermitian matrix $X^\dagger X$, and the post-measurement state uses it on the positive semidefinite $E$. A post-measurement state of an outcome of probability $0$ is the zero matrix; every statement weights it by that probability. Separable decompositions are finite: in finite dimension Carathéodory's theorem makes every mixture of product states a finite one, so no state is lost. Partial traces are written as sums over pairs of configurations that agree off the kept sites.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Section 1.2 (pp. 4-5), Eq. (18) (p. 16), Section 3.2, Eqs. (23)-(24) (p. 18)

import Mathlib
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-!
# Quantum states, marginals, trace norm, entropies, mutual informations, channels, measurements

Brandão, Harrow, *Product-state Approximations to Quantum Ground States*, arXiv:1310.0017v2,
Section 1.2 (p. 4–5), Section 2.3, Eq. (18) (p. 16), Section 3.2, Eqs. (23)–(24) (p. 18).

* A finite-dimensional system is `ℂ^ι` for a finite type `ι`; operators are `Matrix ι ι ℂ`.
  A multipartite system has sites `v : V` (a finite type) with local spaces `ℂ^{Q v}`; its
  operators are matrices indexed by configurations `∀ v, Q v`. The `n`-qudit register of the
  paper is `V = Fin n`, `Q v = Fin d`, i.e. `Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ`.
* A **state** (density matrix) is positive semidefinite with trace one (Section 1.2).
* Marginals are partial traces (Section 1.2): `margS S ρ` is the marginal `ρ^S` on a set of
  sites `S`, `siteMarg ρ v` the single-site marginal `ρ^{Q_v}`, `marginalEmb i ρ` the marginal
  on the ordered tuple of distinct sites `i = (i₁,…,i_k)`, i.e. `ρ^{Q_{i₁}…Q_{i_k}}`.
* `‖X‖₁ = tr √(X†X)` is the trace norm (Section 1.2, p. 5).
* Entropies are von Neumann entropies in **nats**, `S(ρ) = −tr ρ ln ρ` (Section 1.2): the
  published platform definition `FuchsThesis.Holevo.vnEntropy`.
* `I(A:B) = S(A) + S(B) − S(AB)`, `I(A:B|C) = S(AC) + S(BC) − S(ABC) − S(C)` (Section 1.2);
  the multipartite mutual information `I(Q₁:…:Q_k) = Σ S(Q_i) − S(Q₁…Q_k)` (23); for a
  quantum-classical state `Σ_r p_r ρ_r ⊗ |r⟩⟨r|` the conditional multipartite mutual information
  `I(Q₁:…:Q_k|R) = Σ_r p_r I(Q₁:…:Q_k)_{ρ_r}` (24).
* A quantum channel is given by Kraus operators `Σ_l K_l ρ K_l†`, `Σ_l K_l† K_l = I`; local
  channels act on each site.
* A measurement is the quantum-classical channel of a finite POVM `{M_x}`,
  `Λ(ρ) = Σ_x tr(M_x ρ) |x⟩⟨x|` (18).
-/

/-- A **state** (density matrix): positive semidefinite with unit trace (Section 1.2). -/
def IsState {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A probability vector on a finite set: nonnegative entries summing to one. -/
def IsProb {ι : Type} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The **trace norm** `‖X‖₁ = tr √(X†X)` (Section 1.2, p. 5). -/
noncomputable def traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc Real.sqrt (Xᴴ * X))).re

/-- The von Neumann **entropy in nats**, `S(ρ) = −tr ρ ln ρ` (Section 1.2): the published
definition `FuchsThesis.Holevo.vnEntropy`. -/
noncomputable abbrev entropy {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  FuchsThesis.Holevo.vnEntropy ρ

section Bipartite

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- Partial trace over the second factor: `ρ^A = tr_B ρ^{AB}`. -/
def trR (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- Partial trace over the first factor: `ρ^B = tr_A ρ^{AB}`. -/
def trL (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Quantum **mutual information** `I(A:B) = S(A) + S(B) − S(AB)` of a state on `A ⊗ B`
(Section 1.2), in nats. -/
noncomputable def qMI (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  entropy (trR ρ) + entropy (trL ρ) - entropy ρ

/-- The `AC` marginal of a state on `A ⊗ B ⊗ C`. -/
def margAC (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) : Matrix (α × γ) (α × γ) ℂ :=
  fun x y => ∑ b, ρ (x.1, b, x.2) (y.1, b, y.2)

/-- The `BC` marginal of a state on `A ⊗ B ⊗ C`. -/
def margBC (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) : Matrix (β × γ) (β × γ) ℂ :=
  fun x y => ∑ a, ρ (a, x.1, x.2) (a, y.1, y.2)

/-- The `C` marginal of a state on `A ⊗ B ⊗ C`. -/
def margC (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) : Matrix γ γ ℂ :=
  fun c c' => ∑ a, ∑ b, ρ (a, b, c) (a, b, c')

/-- Quantum **conditional mutual information**
`I(A:B|C) = S(AC) + S(BC) − S(ABC) − S(C)` of a state on `A ⊗ B ⊗ C` (Section 1.2), in nats. -/
noncomputable def qCMI (ρ : Matrix (α × β × γ) (α × β × γ) ℂ) : ℝ :=
  entropy (margAC ρ) + entropy (margBC ρ) - entropy ρ - entropy (margC ρ)

end Bipartite

section Multipartite

variable {V : Type} [Fintype V] [DecidableEq V] {Q : V → Type} [∀ v, Fintype (Q v)]
  [∀ v, DecidableEq (Q v)]

/-- The tensor product `⊗_v σ_v` of a family of operators, on `⊗_v ℂ^{Q v}`. -/
def piTensor (σ : ∀ v, Matrix (Q v) (Q v) ℂ) : Matrix (∀ v, Q v) (∀ v, Q v) ℂ :=
  fun x y => ∏ v, σ v (x v) (y v)

/-- The **marginal** `ρ^S = tr_{V∖S} ρ` of an operator on the sites in the set `S` (partial trace
over all other sites; Section 1.2). -/
def margS (S : Finset V) (ρ : Matrix (∀ v, Q v) (∀ v, Q v) ℂ) :
    Matrix (∀ v : {v // v ∈ S}, Q v) (∀ v : {v // v ∈ S}, Q v) ℂ :=
  fun x y => ∑ u, ∑ w,
    if (∀ v : {v // v ∈ S}, u v = x v) ∧ (∀ v : {v // v ∈ S}, w v = y v) ∧ (∀ v, v ∉ S → u v = w v)
    then ρ u w else 0

/-- The **single-site marginal** `ρ^{Q_i}` (partial trace over all sites other than `i`). -/
def siteMarg (ρ : Matrix (∀ v, Q v) (∀ v, Q v) ℂ) (i : V) : Matrix (Q i) (Q i) ℂ :=
  fun a b => ∑ u, ∑ w, if u i = a ∧ w i = b ∧ (∀ v, v ≠ i → u v = w v) then ρ u w else 0

/-- Multipartite **mutual information** (23):
`I(Q₁:…:Q_k) = S(Q₁) + … + S(Q_k) − S(Q₁…Q_k)`, in nats. -/
noncomputable def multiMI (ρ : Matrix (∀ v, Q v) (∀ v, Q v) ℂ) : ℝ :=
  ∑ v, entropy (siteMarg ρ v) - entropy ρ

/-- The quantum-classical state `Σ_r p_r ρ_r ⊗ |r⟩⟨r|_R` of a probability vector `p` and a
family of operators `ρ_r` (Section 3.2). -/
def cqState {R ι : Type} [Fintype R] [DecidableEq R] (p : R → ℝ) (ρ : R → Matrix ι ι ℂ) :
    Matrix (ι × R) (ι × R) ℂ :=
  fun x y => if x.2 = y.2 then (p x.2 : ℂ) * ρ x.2 x.1 y.1 else 0

/-- Conditional multipartite mutual information of a quantum-classical state (24):
`I(Q₁:…:Q_k|R) = Σ_r p_r I(Q₁:…:Q_k)_{ρ_r}`. -/
noncomputable def condMultiMI {R : Type} [Fintype R] (p : R → ℝ)
    (ρ : R → Matrix (∀ v, Q v) (∀ v, Q v) ℂ) : ℝ :=
  ∑ r, p r * multiMI (ρ r)

/-- The conditional mutual information `I(A:B|R) = S(AR) + S(BR) − S(ABR) − S(R)` of Section 1.2,
evaluated on the quantum-classical state `Σ_r p_r ρ_r ⊗ |r⟩⟨r|_R`, for sets of sites `A`, `B`
(the systems `Q_A`, `Q_B`) and the classical register `R`. -/
noncomputable def qcCMI {R : Type} [Fintype R] [DecidableEq R] (p : R → ℝ)
    (ρ : R → Matrix (∀ v, Q v) (∀ v, Q v) ℂ) (A B : Finset V) : ℝ :=
  entropy (cqState p fun r => margS A (ρ r)) + entropy (cqState p fun r => margS B (ρ r))
    - entropy (cqState p fun r => margS (A ∪ B) (ρ r))
    - entropy (Matrix.diagonal fun r => (p r : ℂ))

/-- Kraus operators `{K_l}` of a quantum channel (trace preserving, completely positive):
`Σ_l K_l† K_l = I`. -/
def IsKraus {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {r : ℕ}
    (K : Fin r → Matrix β α ℂ) : Prop :=
  ∑ l, (K l)ᴴ * K l = 1

/-- The product `⊗_v Λ_v` of local channels, `Λ_v(X) = Σ_l K_{v,l} X K_{v,l}†`, applied to an
operator on `⊗_v ℂ^{Q v}`; the output lives on `⊗_v ℂ^{Q' v}`. -/
def localChannel {Q' : V → Type} [∀ v, Fintype (Q' v)] {r : V → ℕ}
    (K : ∀ v, Fin (r v) → Matrix (Q' v) (Q v) ℂ) (ρ : Matrix (∀ v, Q v) (∀ v, Q v) ℂ) :
    Matrix (∀ v, Q' v) (∀ v, Q' v) ℂ :=
  fun x' y' => ∑ l : (∀ v, Fin (r v)), ∑ x, ∑ y,
    (∏ v, K v (l v) (x' v) (x v)) * ρ x y * (∏ v, star (K v (l v) (y' v) (y v)))

end Multipartite

section Measurement

/-- A finite **POVM** `{M_x}`: `M_x ≥ 0` and `Σ_x M_x = I` (Section 2.3, p. 16). -/
def IsPOVM {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] (M : X → Matrix ι ι ℂ) : Prop :=
  (∀ x, (M x).PosSemidef) ∧ ∑ x, M x = 1

/-- The **measurement channel** (18): `Λ(ρ) = Σ_x tr(M_x ρ) |x⟩⟨x|`. -/
def measure {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] (M : X → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix X X ℂ :=
  Matrix.diagonal fun x => (M x * ρ).trace

variable {α β X₁ X₂ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

/-- `(Λ₁ ⊗ Λ₂)(ρ) = Σ_{x₁,x₂} tr((M¹_{x₁} ⊗ M²_{x₂}) ρ) |x₁x₂⟩⟨x₁x₂|`: both systems measured. -/
def measBoth (M₁ : X₁ → Matrix α α ℂ) (M₂ : X₂ → Matrix β β ℂ)
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix (X₁ × X₂) (X₁ × X₂) ℂ :=
  Matrix.diagonal fun x => (Matrix.kroneckerMap (· * ·) (M₁ x.1) (M₂ x.2) * ρ).trace

/-- `(id ⊗ Λ₂)(ρ) = Σ_x tr_B((I ⊗ M_x) ρ) ⊗ |x⟩⟨x|`: only the second system measured. -/
def measRight (M₂ : X₂ → Matrix β β ℂ) (ρ : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × X₂) (α × X₂) ℂ :=
  fun x y => if x.2 = y.2 then ∑ b, ∑ b', M₂ x.2 b b' * ρ (x.1, b') (y.1, b) else 0

end Measurement

section Qudits

variable {d : ℕ}

/-- `Λ^{⊗k}(ξ) = Σ_{x⃗} tr((M_{x₁} ⊗ ⋯ ⊗ M_{x_k}) ξ) |x⃗⟩⟨x⃗|`, the `k`-fold product of the
measurement channel (18) applied to an operator on `(ℂ^d)^{⊗k}`. -/
def measPow {X : Type} [Fintype X] [DecidableEq X] (M : X → Matrix (Fin d) (Fin d) ℂ) (k : ℕ)
    (ξ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) : Matrix (Fin k → X) (Fin k → X) ℂ :=
  measure (fun xs : Fin k → X => piTensor (Q := fun _ : Fin k => Fin d) fun l => M (xs l)) ξ

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The marginal `ρ^{Q_{i₁}…Q_{i_k}}` of an operator on the qudits `V → Fin d` on the ordered
tuple of distinct sites `i = (i₁, …, i_k)` (partial trace over all other sites). -/
def marginalEmb {ι : Type} [Fintype ι] (i : ι ↪ V) (ρ : Matrix (V → Fin d) (V → Fin d) ℂ) :
    Matrix (ι → Fin d) (ι → Fin d) ℂ :=
  fun x y => ∑ u, ∑ w,
    if u ∘ i = x ∧ w ∘ i = y ∧ (∀ v, (∀ a, i a ≠ v) → u v = w v) then ρ u w else 0

/-- The operator `A` acting on the ordered tuple of distinct qudits `j = (j₁, …, j_m)`, tensored
with the identity on all other qudits. -/
def embedEmb {ι : Type} [Fintype ι] (j : ι ↪ V) (A : Matrix (ι → Fin d) (ι → Fin d) ℂ) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  fun x y => if ∀ v, (∀ a, j a ≠ v) → x v = y v then A (x ∘ j) (y ∘ j) else 0

/-- The operator `A` acting on the set of qudits `S`, tensored with the identity on all other
qudits. -/
def embedS (S : Finset V) (A : Matrix ({v // v ∈ S} → Fin d) ({v // v ∈ S} → Fin d) ℂ) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  fun x y => if ∀ v, v ∉ S → x v = y v then A (fun v => x v) (fun v => y v) else 0

/-- The POVM element `M_{x₁} ⊗ ⋯ ⊗ M_{x_m}` on the qudits `Q_{j₁} … Q_{j_m}`, tensored with the
identity elsewhere: outcome `x⃗` of `Λ^{⊗m}` applied to `Q_{j⃗}`. -/
def measOp {X : Type} {m : ℕ} (M : X → Matrix (Fin d) (Fin d) ℂ) (j : Fin m ↪ V)
    (xs : Fin m → X) : Matrix (V → Fin d) (V → Fin d) ℂ :=
  embedEmb j (piTensor (Q := fun _ : Fin m => Fin d) fun l => M (xs l))

/-- The probability `tr((M_{x₁} ⊗ ⋯ ⊗ M_{x_m})_{Q_{j⃗}} ρ)` of the outcomes `x⃗` when `Λ^{⊗m}`
is applied to `Q_{j⃗}`. -/
noncomputable def outcomeProb {X : Type} {m : ℕ} (ρ : Matrix (V → Fin d) (V → Fin d) ℂ)
    (M : X → Matrix (Fin d) (Fin d) ℂ) (j : Fin m ↪ V) (xs : Fin m → X) : ℝ :=
  (measOp M j xs * ρ).trace.re

/-- The **post-measurement state** conditioned on the outcomes `x⃗` of `Λ^{⊗m}` on `Q_{j⃗}`:
`√E ρ √E / tr(E ρ)` with `E = (M_{x₁} ⊗ ⋯ ⊗ M_{x_m})_{Q_{j⃗}}`. Its marginals on the unmeasured
qudits are those of the state `ρ_{j⃗,x⃗}` of Theorem 17. (When the outcome has probability `0` the
value is `0`; such terms carry weight `0`.) -/
noncomputable def postState {X : Type} {m : ℕ} (ρ : Matrix (V → Fin d) (V → Fin d) ℂ)
    (M : X → Matrix (Fin d) (Fin d) ℂ) (j : Fin m ↪ V) (xs : Fin m → X) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  ((outcomeProb ρ M j xs : ℂ)⁻¹) •
    (cfc Real.sqrt (measOp M j xs) * ρ * cfc Real.sqrt (measOp M j xs))

end Qudits

section Separable

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- A **globally separable** state (Section 1.2, p. 5): `σ = Σ_z p_z σ_z^{Q_1} ⊗ ⋯ ⊗ σ_z^{Q_n}`
for a probability distribution `(p_z)` (finitely many `z`) and single-qudit states `σ_z^{Q_i}`. -/
def IsGloballySeparable (σ : Matrix (V → Fin d) (V → Fin d) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (τ : Fin r → V → Matrix (Fin d) (Fin d) ℂ),
    IsProb p ∧ (∀ z i, IsState (τ z i)) ∧
      σ = ∑ z, (p z : ℂ) • piTensor (Q := fun _ : V => Fin d) (τ z)

/-- The tensor product `σ^{V_1} ⊗ ⋯ ⊗ σ^{V_b}` over the blocks `V_b = B⁻¹(b)` of a partition of
the qudits given by a block map `B`. -/
def blockTensor {β : Type} [Fintype β] [DecidableEq β] (B : V → β)
    (τ : ∀ b : β, Matrix ({a // B a = b} → Fin d) ({a // B a = b} → Fin d) ℂ) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  fun x y => ∏ b, τ b (fun a => x a.1) (fun a => y a.1)

/-- A state **separable with respect to the partition** `V_1 : … : V_m` into the blocks
`V_b = B⁻¹(b)` (Section 1.2, p. 5): `σ = Σ_z p_z σ_z^{V_1} ⊗ ⋯ ⊗ σ_z^{V_m}` with block states
`σ_z^{V_b}` (finitely many `z`). -/
def IsBlockSeparable {β : Type} [Fintype β] [DecidableEq β] (B : V → β)
    (σ : Matrix (V → Fin d) (V → Fin d) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ)
    (τ : Fin r → ∀ b : β, Matrix ({a // B a = b} → Fin d) ({a // B a = b} → Fin d) ℂ),
    IsProb p ∧ (∀ z b, IsState (τ z b)) ∧ σ = ∑ z, (p z : ℂ) • blockTensor B (τ z)

end Separable

end ProductStateApprox


