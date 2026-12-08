-- Prove2me | Definitions.hex_24.hex_61.Def_ThermalShadow_PhaseQuery
-- name    : ThermalShadow_PhaseQuery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:41.142571+00:00
-- url     : https://prove2.me/theorems/2461ea3e-b74f-5595-aa0f-5a510709c1cb
-- title:
--   Phase oracles, $T$-query algorithms, and sample-and-query algorithms for classical Hamiltonians
-- statement:
--   * For $f:B\to\mathbb R$ on a finite set $B$, the phase oracle is $O_f|b\rangle=e^{\pi if(b)}|b\rangle$. The controlled oracle $cO_f=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes O_f$ is tensored with the identity on a finite workspace $W$.
--   * A $T$-query algorithm has unitaries $U_0,\dots,U_T$ and an initial state $\rho_0$. With oracle $f$ its output is $\rho_f=V_f\rho_0V_f^\dagger$, where $V_f=U_T(cO_f\otimes I_W)U_{T-1}\cdots U_1(cO_f\otimes I_W)U_0$. For a distribution $\mu$ on Boolean functions, $\rho_F=\sum_f\mu(f)\rho_f$.
--   * A classical $n$-qubit Hamiltonian is diagonal with $H_{jj}=f(j)\in\{0,1\}$; its phase oracle $|j\rangle\mapsto(-1)^{H_{jj}}|j\rangle$ is $O_f$.
--   * A sample-and-query algorithm:
--     - receives $S$ i.i.d. samples $y$ of the Gibbs distribution $\langle b|\rho_\beta|b\rangle$;
--     - then runs a $T$-query algorithm, whose unitaries may depend on $y$, from a fixed basis state;
--     - measures in the computational basis and outputs $M$ estimates computed from $y$ and the outcome.
--
--     Its success probability is the probability that every estimate is within $\varepsilon$ of $\operatorname{Tr}[\rho_\beta O_i]$.
--
--   **Formalization Note** For a diagonal $\rho_\beta$ a copy of the state is a classical mixture of basis states. Providing the samples first loses no generality, as in the paper's proof (p. 24): the algorithm can prepare $|y_s\rangle$ in its workspace.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Lemma 7, p. 21; Theorem 2, p. 6 (restated p. 22)

import Mathlib
import Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic

/-!
# Phase oracles, `T`-query algorithms (Lemma 7), and sample-and-query estimation algorithms for
classical Hamiltonians (Theorem 2)

Chen, Gilyén, arXiv:2603.16845v2, Lemma 7 (p. 21) and Theorem 2 (p. 6, restated p. 22).

**Phase oracles.**
* For `f : B → ℝ` on a finite label set `B`, `O_f|b⟩ = e^{πi f(b)}|b⟩` (`phaseOracle`).
* The controlled oracle `cO_f = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ O_f`, tensored with the identity on a finite
  workspace `W`, acts on `ℂ² ⊗ ℂ^B ⊗ ℂ^W`: basis `(c, b, w)`, diagonal entry `e^{πi f(b)}` if `c`
  is set and `1` otherwise (`ctrlPhase`).

**`T`-query algorithms.**
* A `T`-query algorithm is given by unitaries `U_0, …, U_T` on `ℂ² ⊗ ℂ^B ⊗ ℂ^W` and an initial
  density matrix `ρ₀`.
* With oracle `f` its output is `ρ_f = V_f ρ₀ V_f†`, where
  `V_f = U_T (cO_f ⊗ I_W) U_{T−1} ⋯ U_1 (cO_f ⊗ I_W) U_0` (`queryOutput`).
* For a probability distribution `μ` on Boolean functions `B → {0,1}`,
  `ρ_F = E_{f∼μ} ρ_f = ∑_f μ(f) ρ_f` (`mixedQueryOutput`). The finite set `F` of Lemma 7 is the
  support of `μ`.

**Theorem 2 model.**
* A classical Hamiltonian on `n` qubits is diagonal with `{0,1}` diagonal `H_{jj} = f(j)`
  (`diagHam f`); its phase oracle is `|j⟩ ↦ (−1)^{H_{jj}}|j⟩ = O_f`.
* A `SampleQueryAlg n M S T W`:
  - receives `S` i.i.d. samples `y` of the Gibbs distribution `ρ_β(b) = ⟨b|ρ_β|b⟩`, which are copies
    of the diagonal Gibbs state measured in the computational basis;
  - then runs a `T`-query algorithm whose unitaries may depend on `y`, from the basis state `x₀`;
  - measures `ℂ² ⊗ ℂ^B ⊗ ℂ^W` in the computational basis, and outputs `M` estimates `out y x`
    computed from the samples and the outcome `x`.
* Since `ρ_β` is diagonal, a copy of it is a classical mixture of basis states. Receiving the
  samples first loses no generality (the paper does the same, p. 24): a copy of `ρ_β` is the
  computational-basis state `|y_s⟩`, which the algorithm can prepare in its workspace.
* `sqSuccess` is the probability that every estimate is within `ε` of `Tr[ρ_β O_i]`.
-/

namespace ThermalShadow

open Matrix

/-- The phase oracle `O_f|b⟩ = e^{πi f(b)}|b⟩`. -/
noncomputable def phaseOracle {B : Type*} [Fintype B] [DecidableEq B] (f : B → ℝ) :
    Matrix B B ℂ :=
  Matrix.diagonal fun b => Complex.exp (Real.pi * Complex.I * (f b : ℂ))

/-- The controlled phase oracle tensored with the workspace identity, on `ℂ² ⊗ ℂ^B ⊗ ℂ^W`:
`cO_f ⊗ I_W`. -/
noncomputable def ctrlPhase {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] (f : B → ℝ) : Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  Matrix.diagonal fun x => if x.1 then Complex.exp (Real.pi * Complex.I * (f x.2.1 : ℂ)) else 1

/-- `V_f = U_T (cO_f ⊗ I) U_{T−1} ⋯ U_1 (cO_f ⊗ I) U_0`. -/
noncomputable def queryUnitary {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] {T : ℕ} (U : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (f : B → ℝ) : Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  (List.ofFn fun j : Fin T => U j.succ * ctrlPhase (W := W) f).reverse.prod * U 0

/-- The output state `ρ_f = V_f ρ₀ V_f†` of a `T`-query algorithm with oracle `f`. -/
noncomputable def queryOutput {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] {T : ℕ} (U : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (ρ₀ : Matrix (Bool × B × W) (Bool × B × W) ℂ) (f : B → ℝ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  queryUnitary U f * ρ₀ * (queryUnitary U f)ᴴ

/-- The real phase function `b ↦ f(b) ∈ {0, 1}` of a Boolean function. -/
def boolPhase {B : Type*} (f : B → Bool) : B → ℝ := fun b => if f b then 1 else 0

/-- `ρ_F = ∑_f μ(f) ρ_f` for a distribution `μ` on Boolean functions `B → {0,1}`. -/
noncomputable def mixedQueryOutput {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] {T : ℕ} (U : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (ρ₀ : Matrix (Bool × B × W) (Bool × B × W) ℂ) (μ : (B → Bool) → ℝ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  ∑ f, (μ f : ℂ) • queryOutput U ρ₀ (boolPhase f)

/-- The classical (diagonal) Hamiltonian `H_{jj} = f(j) ∈ {0, 1}`. -/
def diagHam {n : ℕ} (f : (Fin n → Bool) → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun b => if f b then 1 else 0

/-- An estimation algorithm for `M` observables of a classical `n`-qubit Hamiltonian that uses
`S` Gibbs samples and `T` controlled phase-oracle queries, with a finite workspace `W`. -/
structure SampleQueryAlg (n M S T : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- The initial basis state. -/
  x₀ : Bool × (Fin n → Bool) × W
  /-- The unitaries `U_0, …, U_T`, chosen after seeing the samples. -/
  U : (Fin S → (Fin n → Bool)) → Fin (T + 1) →
    Matrix.unitaryGroup (Bool × (Fin n → Bool) × W) ℂ
  /-- The `M` estimates, from the samples and the final measurement outcome. -/
  out : (Fin S → (Fin n → Bool)) → (Bool × (Fin n → Bool) × W) → Fin M → ℝ

open Classical in
/-- The probability that all estimates of a `SampleQueryAlg` are within `ε` of `Tr[ρ_β O_i]` for
the classical Hamiltonian `diagHam f`. The samples are i.i.d. from `ρ_β(b) = ⟨b|ρ_β|b⟩`. The
outcome `x` has probability `|⟨x|V_{f,y}|x₀⟩|²`. -/
noncomputable def sqSuccess {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (alg : SampleQueryAlg n M S T W) (β : ℝ) (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → Bool) (ε : ℝ) : ℝ :=
  ∑ y : Fin S → (Fin n → Bool),
    (∏ s, (gibbs β (diagHam f) (y s) (y s)).re) *
      ∑ x, (if ∀ i, |alg.out y x i - expect (gibbs β (diagHam f)) (O i)| ≤ ε then
        Complex.normSq (queryUnitary (fun j => (alg.U y j : Matrix _ _ ℂ)) (boolPhase f) x alg.x₀)
        else 0)

end ThermalShadow


