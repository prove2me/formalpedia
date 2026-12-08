-- Prove2me | Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
-- name    : SustainedComplexity_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:34.928473+00:00
-- url     : https://prove2.me/theorems/b50411d6-21fc-533e-8317-ca76e96a69b1
-- title:
--   Two-qubit channels, circuits, ε-robust (relative) circuit complexity C_ε, the covering-net set 𝒢_G, the diamond norm and fast-forwarding
-- statement:
--   1. (Eq. (1)) $\mathcal G$, the two-qubit channels on $m$ qubits: $\Phi\otimes\mathrm{id}$ with $\Phi$ a completely positive trace-preserving map on a set of at most two qubits.
--   2. (Definition S1) For an $n$-qubit state $\rho$ (qubits $S$) and a reference state $\sigma$ on $m=n+k$ qubits (system $S$ followed by $k$ ancillas $R$): $C_\varepsilon(\rho|\sigma)$ is the least $C$ with $\tfrac12\|\rho-\operatorname{tr}_R(\mathcal N_C\circ\cdots\circ\mathcal N_1[\sigma])\|_1\le\varepsilon$, $\mathcal N_i\in\mathcal G$; $C_\varepsilon(\rho)=\min_{m\ge n}\min_{\sigma\in\mathcal M_m}C_\varepsilon(\rho|\sigma)$ over all product states (pure or mixed) $\sigma$.
--   3. (Proposition S1) $\mathcal G_G$, the compositions of $G$ channels of $\mathcal G$ on $m$ qubits; $\|\Phi\|_\diamond\le\varepsilon$ means $\|(\Phi\otimes\mathrm{id})(X)\|_1\le\varepsilon$ for every $X$ with $\|X\|_1\le1$ (reference system of the same dimension).
--   4. (Definition S5) $H$ is $\varepsilon$-approximately fast-forwardable with complexity $G$ if for every time $t\ge0$ and every pure state $\phi$, $G$ two-qubit channels applied to $\phi\otimes\tau$ ($\tau$ a product state of ancillas), followed by the partial trace over the ancillas, give a state within trace distance $\varepsilon$ of $\phi(t)=e^{-iHt}\phi e^{iHt}$.
--   5. The conclusion of Theorems S1-S2: for every $A$ with $|A|>(1-\gamma/8)n$, $\Pr_t[C_\varepsilon(\psi_A(t))\le e^{\gamma n/8}]\le\exp(-e^{\gamma n/8})$, $\psi_A(t)$ a state of the $|A|$ qubits of $A$.
--
--   **Formalization Note** Channels are the published `MatrixMap` CPTP maps; $\Phi\otimes\mathrm{id}$ is written entrywise. $C_\varepsilon$ is an infimum over $\mathbb N$; every density matrix can be prepared exactly from a product state with finitely many two-qubit channels, so on states the set is nonempty and the infimum is the minimum. Mixed product reference states are included, as Corollary S6's proof requires ($C_\varepsilon(I/2^{|A|})=0$). Definition S5 says "quantum circuit with G two-qubit gates" and "any initial state"; here two-qubit channels and ancillas are allowed and initial states are pure, $t\ge0$ (the dynamics of the paper), which makes fast-forwarding easier and the no-go of Corollary S3 stronger.
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Eq. (1) and Definition S1, SM p. 2 (PDF 11); Proposition S1, SM p. 3 (PDF 12); Definition S5, SM p. 27 (PDF 36)

import Mathlib
import Definitions.hex_79.hex_05.Def_QuantumInfo_Channels_MatrixMap
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical

/-!
# Two-qubit channels, circuits, ε-robust circuit complexity, the diamond norm and fast-forwarding

arXiv:2609.26885v2, SM Sec. I C: Eq. (1), Definition S1, Eqs. (2)-(3) (SM p. 2, PDF 11);
Proposition S1 (SM p. 3, PDF 12); Definition S5 (SM p. 27, PDF 36).

Quantum channels are completely positive trace-preserving linear maps (`MatrixMap`,
`MatrixMap.IsCompletelyPositive`, `MatrixMap.IsTracePreserving`, published QuantumInfo
definitions). A channel on the qubits `T` acts on the whole system as `Φ ⊗ id`.
-/

/-- `Φ` is a quantum channel: a completely positive, trace-preserving linear map. -/
def IsChannel {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : MatrixMap ι ι ℂ) : Prop :=
  Φ.IsCompletelyPositive ∧ Φ.IsTracePreserving

/-- The configuration `x` with the qubits of `T` overwritten by `a`. -/
def override {S : Type*} (T : Finset S) (x : Config S) (a : Config T) : Config S :=
  fun v => if h : v ∈ T then a ⟨v, h⟩ else x v

/-- `Φ ⊗ id_{Tᶜ}`: a map `Φ` on the qubits of `T` acting on an operator of the whole system,
`(Φ ⊗ id)(X)_{x,y} = ∑_{a,b} Φ(|a⟩⟨b|)_{x_T, y_T} X_{(a, x_{Tᶜ}), (b, y_{Tᶜ})}`. -/
def embedMap {S : Type*} [Fintype S] [DecidableEq S] (T : Finset S)
    (Φ : MatrixMap (Config T) (Config T) ℂ) (X : Op S) : Op S :=
  fun x y => ∑ a : Config T, ∑ b : Config T,
    Φ (Matrix.single a b 1) (restrict T x) (restrict T y) * X (override T x a) (override T y b)

/-- The set `𝒢 = {N : |supp N| ≤ 2}` of two-qubit channels on the system with sites `S`
(Eq. (1)): `Φ ⊗ id` for a channel `Φ` on a set `T` of at most two qubits. -/
def twoQubitChannels (S : Type*) [Fintype S] [DecidableEq S] : Set (Op S → Op S) :=
  {N | ∃ T : Finset S, T.card ≤ 2 ∧
    ∃ Φ : MatrixMap (Config T) (Config T) ℂ, IsChannel Φ ∧ N = embedMap T Φ}

/-- The composition `N_G ∘ ⋯ ∘ N_1` applied to `X` (`N 0` acts first). -/
def runCircuit {α : Type*} {G : ℕ} (N : Fin G → (α → α)) (X : α) : α :=
  (List.ofFn N).foldl (fun τ M => M τ) X

/-- Partial trace over the ancilla qubits `R = Fin k` of the system `S ⊕ Fin k`
(system qubits `S`, ancillas `Fin k`). -/
def ptraceAnc {S : Type*} {k : ℕ} [Fintype S] (ρ : Op (S ⊕ Fin k)) : Op S :=
  fun x y => ∑ e : Config (Fin k), ρ (Sum.elim x e) (Sum.elim y e)

/-- `ρ ⊗ τ` on the system `S ⊕ Fin k`. -/
def tensorAnc {S : Type*} {k : ℕ} (ρ : Op S) (τ : Op (Fin k)) : Op (S ⊕ Fin k) :=
  fun x y => ρ (x ∘ Sum.inl) (y ∘ Sum.inl) * τ (x ∘ Sum.inr) (y ∘ Sum.inr)

/-- Relative preparability (Definition S1, Eq. (2)): `G` two-qubit channels applied to the
reference state `σ` on `m = |S| + k` qubits, followed by the partial trace over the `k` ancillas,
give a state within trace distance `ε` of `ρ`. -/
def CanPrepareFrom {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ} (ε : ℝ) (ρ : Op S)
    (σ : Op (S ⊕ Fin k)) (G : ℕ) : Prop :=
  ∃ N : Fin G → (Op (S ⊕ Fin k) → Op (S ⊕ Fin k)),
    (∀ i, N i ∈ twoQubitChannels (S ⊕ Fin k)) ∧ traceDist ρ (ptraceAnc (runCircuit N σ)) ≤ ε

/-- `ρ` can be prepared to trace distance `ε` with `G` two-qubit channels from some product state
(pure or mixed) on `m ≥ n` qubits (Definition S1, Eq. (3)). -/
def CanPrepare {S : Type*} [Fintype S] [DecidableEq S] (ε : ℝ) (ρ : Op S) (G : ℕ) : Prop :=
  ∃ (k : ℕ) (σ : Op (S ⊕ Fin k)), IsProductState σ ∧ CanPrepareFrom ε ρ σ G

/-- The ε-robust relative circuit complexity `C_ε(ρ|σ)` (Definition S1, Eq. (2)): the least number
of two-qubit channels preparing `ρ` from `σ` to trace distance `ε`. -/
def relComplexity {S : Type*} [Fintype S] [DecidableEq S] {k : ℕ} (ε : ℝ) (ρ : Op S)
    (σ : Op (S ⊕ Fin k)) : ℕ :=
  sInf {G | CanPrepareFrom ε ρ σ G}

/-- The ε-robust circuit complexity `C_ε(ρ) = min_{m ≥ n} min_{σ ∈ M_m} C_ε(ρ|σ)`
(Definition S1, Eq. (3)): the least `G` with `CanPrepare ε ρ G`. For a state of the qubits `S`,
`n = |S|`. (Every density matrix can be prepared exactly from a product state with finitely many
two-qubit channels, so the set is nonempty on states.) -/
def robustComplexity {S : Type*} [Fintype S] [DecidableEq S] (ε : ℝ) (ρ : Op S) : ℕ :=
  sInf {G | CanPrepare ε ρ G}

/-- The set `𝒢_G` of compositions of `G` two-qubit channels on `m` qubits (Proposition S1). -/
def circuitMaps (m G : ℕ) : Set (Op (Fin m) → Op (Fin m)) :=
  {F | ∃ N : Fin G → (Op (Fin m) → Op (Fin m)),
    (∀ i, N i ∈ twoQubitChannels (Fin m)) ∧ F = runCircuit N}

/-- `(Φ ⊗ id_κ)(X)`: the map `Φ` acting on the first tensor
factor of an operator on `ι × κ`, block by block. -/
def tensorIdApply {ι κ : Type*} (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun p q => Φ (fun x y => X (x, p.2) (y, q.2)) p.1 q.1

/-- `‖Φ‖_⋄ ≤ ε` for the diamond norm `‖Φ‖_⋄ = sup_{‖X‖₁ ≤ 1} ‖(Φ ⊗ id)(X)‖₁` (reference system of
the same dimension), written as a bound over all `X` (no supremum). -/
def DiamondNormLE {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (ε : ℝ) : Prop :=
  ∀ X : Matrix (ι × ι) (ι × ι) ℂ, traceNorm X ≤ 1 → traceNorm (tensorIdApply Φ X) ≤ ε

/-- ε-approximate fast-forwarding with complexity `G` (Definition S5): for every time `t ≥ 0` and
every pure initial state `ϕ`, `G` two-qubit channels acting on `ϕ` and a product state of ancillas
prepare `ϕ(t) = e^{−iHt} ϕ e^{iHt}` to trace distance `ε` (after tracing out the ancillas). -/
def FastForwardable {S : Type*} [Fintype S] [DecidableEq S] (H : Op S) (ε : ℝ) (G : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ ϕ : Vec S, IsUnitVec ϕ →
    ∃ (k : ℕ) (τ : Op (Fin k)), IsProductState τ ∧
      CanPrepareFrom ε (ketbra (evolveVec H t ϕ)) (tensorAnc (ketbra ϕ) τ) G

/-- The conclusion of Theorems S1 and S2 (Eqs. (128)-(129)) for the evolution of `ψ` under `H`:
for every subsystem `A` with `|A| > (1 − γ/8)n`,
`Pr_t[C_ε(ψ_A(t)) ≤ exp(γn/8)] ≤ exp(−exp(γn/8))`, with `Pr_t` the long-time fraction
(`TimeFracLimsupLE`) and `ψ_A(t) = tr_{Aᶜ}|ψ(t)⟩⟨ψ(t)|`, a state of the `|A|` qubits of `A`. -/
def LateTimeComplexityBound {S : Type*} [Fintype S] [DecidableEq S] (H : Op S) (ψ : Vec S)
    (ε γ : ℝ) : Prop :=
  ∀ A : Finset S, (1 - γ / 8) * (Fintype.card S : ℝ) < (A.card : ℝ) →
    TimeFracLimsupLE
      (fun t => (robustComplexity ε (ptrace A (ketbra (evolveVec H t ψ))) : ℝ) ≤
        Real.exp (γ / 8 * (Fintype.card S : ℝ)))
      (Real.exp (-Real.exp (γ / 8 * (Fintype.card S : ℝ))))

end SustainedComplexity


