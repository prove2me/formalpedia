-- Prove2me | Definitions.hex_a6.hex_a4.Def_HarrowNielsenRobust_Simulation
-- name    : HarrowNielsenRobust_Simulation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:13.265902+00:00
-- url     : https://prove2.me/theorems/a6a4a1ee-cd71-54cc-9edd-283e523d86fd
-- title:
--   Classical simulation of separable circuits: valid $l$-bit Bloch vectors, $\rho(\vec s)$ (Eq. (19)), the gate-simulation guarantee (20), true and simulated states (Eq. (23)) and output distributions
-- statement:
--   - A three-vector $\vec s$ is **valid** with $l$ bits (p. 5) if every component lies in $[-1,1]$ and is an integer multiple of $2^{-l}$, and $\|\vec s\|\le1$; a configuration $\vec s=(\vec s_1,\dots,\vec s_q)$ is valid if each $\vec s_j$ is.
--   - $\rho(\vec s)=\bigotimes_j(I+\vec s_j\cdot\vec\sigma)/2$ (Eq. (19)); for a distribution $p$ on configurations, $\sum_{\vec s}p(\vec s)\rho(\vec s)$.
--   - A two-qubit map acting on qubits $a\ne b$ of $q$ qubits (identity on the others).
--   - A stochastic gate-simulation procedure is a transition kernel $K$ ($K(\vec s)$ = output distribution on input $\vec s$); it **simulates** the gate $\mathcal E$ on qubits $a,b$ with constant $c$ and precision $l$ if for every valid $\vec s$ its output is a distribution on valid configurations agreeing with $\vec s$ off $\{a,b\}$, with $D\big(\mathcal E(\rho(\vec s_a)\otimes\rho(\vec s_b)),\sum_{\vec s'}K(\vec s)(\vec s')\rho(\vec s'_a)\otimes\rho(\vec s'_b)\big)\le c2^{-l}$ (Eq. (20)).
--   - For a circuit (gates $\mathcal E_{m+1}$ on qubits $a_m,b_m$) and input $|x\rangle$: $\sigma_0=|x\rangle\langle x|$, $\sigma_{m+1}=\mathcal E_{m+1}(\sigma_m)$; $\tilde p_0$ the point mass at the initial configuration ($\vec s_j=(0,0,\pm1)$), $\tilde p_{m+1}$ its push-forward by $K_{m+1}$, $\tilde\sigma_m=\sum\tilde p_m(\vec s)\rho(\vec s)$ (Eq. (23)).
--   - $p_x(y)$: the distribution of a computational-basis measurement of the qubits in $S$ on the final state; $\tilde p_x(y)$: qubit $k\in S$ reads 0 with probability $(1+s_k^3)/2$ (p. 5), averaged over $\tilde p$.
--
--   **Formalization Note** Distributions are finitely supported real functions with nonnegative values summing to one. Gates are indexed from 0 (`E m` is the paper's $\mathcal E_{m+1}$).
-- source:
--   arXiv:quant-ph/0301108v1, Sec. III B, pp. 4-6

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic

set_option autoImplicit false

open Matrix ComplexOrder Kronecker

/-!
The classical simulation of circuits of separable gates (Sec. III B, pp. 4–6, Harrow–Nielsen,
arXiv:quant-ph/0301108v1): valid `l`-bit Bloch vectors, the states `ρ(s)` (Eq. (19)), a two-qubit
gate acting on a pair of the `q` qubits, the gate-simulation guarantee of Eq. (20) for a stochastic
procedure (a Markov kernel on configurations), the true states `σ_m` and the simulated states
`σ̃_m` (Eq. (23)), and the output distributions `p_x(y)`, `p̃_x(y)`.

A configuration `s` of `q` qubits is a function `Fin q → Fin 3 → ℝ` (the three-vector `s_j` of
qubit `j`); a probability distribution on configurations is a finitely supported function
`Config q →₀ ℝ` with nonnegative values summing to one.
-/

namespace HarrowNielsenRobust

/-- A real three-vector (a Bloch vector), components indexed by `Fin 3` (`x`, `y`, `z`). -/
abbrev Vec3 := Fin 3 → ℝ

/-- A configuration of the classical simulation: one three-vector per qubit. -/
abbrev Config (q : ℕ) := Fin q → Vec3

/-- The Pauli operators `σ_x, σ_y, σ_z`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- The single-qubit operator `(I + s·σ)/2` of a three-vector `s`. -/
noncomputable def bloch (s : Vec3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ∑ i, ((s i : ℝ) : ℂ) • pauli i)

/-- A three-vector is *valid* with `l` bits of precision (p. 5): (a) each component lies in
`[−1, 1]`; (b) each component is specified to `l` bits, i.e. is an integer multiple of `2^{-l}`;
(c) `‖s‖ ≤ 1`. -/
def ValidVec (l : ℕ) (s : Vec3) : Prop :=
  (∀ i, -1 ≤ s i ∧ s i ≤ 1 ∧ ∃ z : ℤ, s i = z / 2 ^ l) ∧ ∑ i, s i ^ 2 ≤ 1

/-- A configuration is valid if each of its three-vectors is valid (p. 5). -/
def ValidConfig {q : ℕ} (l : ℕ) (s : Config q) : Prop :=
  ∀ j, ValidVec l (s j)

/-- `ρ(s) = (I + s_1·σ)/2 ⊗ … ⊗ (I + s_q·σ)/2` (Eq. (19)), on `q` qubits (index `Fin q → Fin 2`). -/
noncomputable def rhoConfig {q : ℕ} (s : Config q) : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  piKronMat (fun j => bloch (s j))

/-- A probability distribution on a type, as a finitely supported function: nonnegative values
summing to one. -/
def IsDist {V : Type*} (p : V →₀ ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ (p.sum fun _ w => w) = 1

/-- The operator `∑_s p(s) ρ(s)` represented by a distribution on configurations (Eqs. (23)–(25)). -/
noncomputable def mixConfig {q : ℕ} (p : Config q →₀ ℝ) :
    Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  p.sum fun s w => ((w : ℝ) : ℂ) • rhoConfig s

/-- The output distribution `p(s') = ∑_s p(s' | s) p(s)` of a stochastic procedure with transition
kernel `K` (`K s` is the output distribution on input `s`) fed the input distribution `p`. -/
noncomputable def pushDist {V : Type*} (K : V → V →₀ ℝ) (p : V →₀ ℝ) : V →₀ ℝ :=
  p.sum fun s w => w • K s

/-- A two-qubit map `E` acting on the qubits `a ≠ b` of a `q`-qubit system (trivially on the
others): `(E_{ab} ⊗ I)(X)_{x,y} = ∑_{u,v} X_{x[u/ab], y[v/ab]} E(|u⟩⟨v|)_{(x_a,x_b),(y_a,y_b)}`. -/
def embedGate {q : ℕ} (a b : Fin q) (E : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    MatrixMap (Fin q → Fin 2) (Fin q → Fin 2) ℂ where
  toFun X := Matrix.of fun x y => ∑ u : Fin 2 × Fin 2, ∑ v : Fin 2 × Fin 2,
    X (Function.update (Function.update x a u.1) b u.2)
      (Function.update (Function.update y a v.1) b v.2) *
    E (Matrix.single u v 1) (x a, x b) (y a, y b)
  map_add' X Y := by
    ext x y; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext x y; simp [Finset.mul_sum, mul_assoc]

/-- The guarantee of the gate simulation procedure for the two-qubit gate `E` on qubits `a, b`
(p. 5, Eq. (20) and "Output of the procedure"): on every valid input `s` the procedure outputs a
distribution `K s` on valid configurations that leave every qubit `k ≠ a, b` unchanged, and the
represented two-qubit state is within trace distance `c 2^{-l}` of `E(ρ(s_a) ⊗ ρ(s_b))`. -/
def SimulatesGate {q : ℕ} (c : ℝ) (l : ℕ) (a b : Fin q)
    (E : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (K : Config q → Config q →₀ ℝ) : Prop :=
  ∀ s, ValidConfig l s →
    IsDist (K s) ∧
    (∀ s' ∈ (K s).support, ValidConfig l s' ∧ ∀ k, k ≠ a → k ≠ b → s' k = s k) ∧
    traceDist (E (bloch (s a) ⊗ₖ bloch (s b)))
      ((K s).sum fun s' w => ((w : ℝ) : ℂ) • (bloch (s' a) ⊗ₖ bloch (s' b))) ≤ c * 2 ^ (-(l : ℤ))

/-- The computational basis state `|x⟩⟨x|` of `q` qubits. -/
def basisState {q : ℕ} (x : Fin q → Fin 2) : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  Matrix.single x x 1

/-- The initial configuration of the simulation (p. 5): `s_j = (0, 0, 1)` if `x_j = 0` and
`(0, 0, −1)` if `x_j = 1`. -/
def initConfig {q : ℕ} (x : Fin q → Fin 2) : Config q :=
  fun j => ![0, 0, if x j = 0 then 1 else -1]

/-- The true state `σ_m` after the first `m` gates (p. 6): `σ_0 = |x⟩⟨x|`,
`σ_{m+1} = E_{m+1}(σ_m)`, where the `(m+1)`-st gate is the two-qubit gate `E m` acting on the qubits
`a m, b m`. -/
def trueState {q : ℕ} (x : Fin q → Fin 2) (a b : ℕ → Fin q)
    (E : ℕ → MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ℕ → Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ
  | 0 => basisState x
  | m + 1 => embedGate (a m) (b m) (E m) (trueState x a b E m)

/-- The distribution `p̃_m` on configurations after `m` steps of the simulation (p. 5): the point
mass at the initial configuration, pushed through the kernels `K 0, …, K (m−1)`. -/
noncomputable def simDist {q : ℕ} (x : Fin q → Fin 2) (K : ℕ → Config q → Config q →₀ ℝ) :
    ℕ → (Config q →₀ ℝ)
  | 0 => Finsupp.single (initConfig x) 1
  | m + 1 => pushDist (K m) (simDist x K m)

/-- The simulated state `σ̃_m = ∑_s p̃_m(s) ρ(s)` (Eq. (23)). -/
noncomputable def simState {q : ℕ} (x : Fin q → Fin 2) (K : ℕ → Config q → Config q →₀ ℝ)
    (m : ℕ) : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ :=
  mixConfig (simDist x K m)

/-- The distribution `p_x(y)` of the outcomes `y` of a computational-basis measurement of the
qubits in `S` on the state `σ`: `∑_{z : z|_S = y} ⟨z|σ|z⟩` (real part; `σ` is a state). -/
noncomputable def measDist {q : ℕ} (S : Finset (Fin q)) (σ : Matrix (Fin q → Fin 2) (Fin q → Fin 2) ℂ)
    (y : {k // k ∈ S} → Fin 2) : ℝ :=
  ∑ z : Fin q → Fin 2, if (∀ k : {k // k ∈ S}, z k = y k) then (σ z z).re else 0

/-- The simulated measurement (p. 5): given a configuration `s`, qubit `k ∈ S` reads `0` with
probability `(1 + s_k^3)/2` and `1` with probability `(1 − s_k^3)/2`, independently; `p̃_x(y)` is
the resulting outcome distribution averaged over the final distribution `p` on configurations. -/
noncomputable def simMeasDist {q : ℕ} (S : Finset (Fin q)) (p : Config q →₀ ℝ)
    (y : {k // k ∈ S} → Fin 2) : ℝ :=
  p.sum fun s w => w * ∏ k : {k // k ∈ S}, (1 + (if y k = 0 then 1 else -1) * s k 2) / 2

end HarrowNielsenRobust


