-- Prove2me | Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
-- name    : GaussRepeaterNoGo_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:14.78763+00:00
-- url     : https://prove2.me/theorems/8d51d3f7-a2bc-5da4-a82e-92604f7f855b
-- title:
--   Operational quantum capacity (qubits per use, no energy constraint, in $[0,\infty]$) of an $N$-mode instrument whose records go to the receiver
-- statement:
--   For an $N$-mode instrument $\mathcal R$ with records $x\in\mathbb R^K$ (a channel when $K=0$), its $n$-fold use $\mathcal R^{\otimes n}$ is the instrument on $nN$ modes with records in $(\mathbb R^K)^n$ that acts as $\bigotimes_i\mathcal R_{x_i}$ on product inputs. An $(n,d,\varepsilon)$ code is an encoder (any CPTP map from $d\times d$ matrices into the $nN$ input modes, no energy constraint), and decoders $\mathcal D_x$ (CPTP into $d\times d$ matrices) that depend on the whole record string, with average entanglement fidelity $\int F_e(\mathcal D_x\circ\mathcal R^{\otimes n}_x\circ\mathcal E)\,dx\ge1-\varepsilon$, $F_e(\Lambda)=d^{-2}\sum_{i,j}\langle i|\Lambda(|i\rangle\langle j|)|j\rangle$. A rate $q$ is achievable if for every $\varepsilon,\delta>0$ and all large $n$ there is an $(n,d,\varepsilon)$ code with $\log_2d\ge n(q-\delta)$; $Q(\mathcal R)=\sup\{q\ge0\text{ achievable}\}\in[0,\infty]$.
--
--   **Formalization Note** With the records given to the decoder, this is the quantum capacity of the channel $\rho\mapsto\int\mathcal R_x(\rho)\otimes|x\rangle\langle x|\,dx$ into $B\otimes L^\infty(\mathbb R^K)$, the paper's $Q(\mathcal R_\eta)$ for $\mathcal R_\eta:A\to BM$; for a channel it is the usual unassisted quantum capacity. Entanglement fidelity and minimum fidelity give the same capacity. The fidelity integrand is required to be integrable (a non-integrable one gives no code). The $n$ copies of $N$ modes are the modes `Fin n × Fin N`.
-- source:
--   arXiv:2606.05097v2, p. 1 (quantum capacity) and p. 3 ($\mathcal R_\eta:A\to BM$)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic

open MeasureTheory
open scoped ENNReal NNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity tensorApply IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

/-!
# Quantum capacity of an `N`-mode instrument with a classical output

Ahmed, Smith, arXiv:2606.05097v2, p. 1 ("The ultimate rate at which quantum information can be
reliably transmitted over arbitrarily many uses of a quantum channel is defined as its quantum
capacity", log base 2, unconstrained input energy) and p. 3 (the repeater chain `R_η : A → BM`,
whose classical register `M` holds all the classical information produced and is delivered to the
receiver).

An `N`-mode instrument `R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)`
(`IsInstrument`) outputs `N` modes and a classical record `x ∈ ℝ^K`. A channel is the case `K = 0`.

* `tensorOps T` — `T₁ ⊗ ⋯ ⊗ T_n` for operators on `N` modes, an operator on the `n·N` modes
  `Fin n × Fin N` (the Fock space of `n` copies is `ℓ²(ℕ^{Fin n × Fin N})`).
* `IsTensorPowerInstr R n P` — `P` is `R^{⊗n}`: an instrument with records `x ∈ (ℝ^K)^n` that
  acts as `⊗_i R (x i)` on product inputs (for almost every record string). Product inputs span a
  trace-norm dense set, so this determines `P` up to null sets.
* `entFidelity Λ` — the entanglement fidelity `⟨Φ_d|(id ⊗ Λ)(Φ_d)|Φ_d⟩ = d⁻² Σ_{ij} ⟨i|Λ(|i⟩⟨j|)|j⟩`
  of a map `Λ` on `d × d` matrices, `Φ_d` the maximally entangled state.
* `IsCode R n d ε` — an `(n, d, ε)` code: an encoder `E` (any CPTP map from `d × d` matrices to the
  `n·N` input modes; no energy constraint), the `n`-fold instrument `P`, and decoders `D x` (CPTP,
  chosen with knowledge of the whole record string `x`) with average entanglement fidelity
  `∫ F_e(D x ∘ P x ∘ E) dx ≥ 1 − ε`.
* `IsAchievableRate R q` — for every `ε, δ > 0` and every large enough `n` there is an
  `(n, d, ε)` code with `log₂ d ≥ n(q − δ)`.
* `quantumCapacity R = sup { q ≥ 0 achievable } ∈ [0, ∞]` (qubits per use).

With the record `x` given to the decoder, this is the quantum capacity of the channel
`ρ ↦ ∫ R x (ρ) ⊗ |x⟩⟨x| dx` into `B ⊗ L^∞(ℝ^K)`, the paper's `Q(R_η)` for `R_η : A → BM`; for a
channel (`K = 0`) it is the usual unassisted quantum capacity. Entanglement fidelity and minimum
fidelity give the same capacity.
-/

namespace GaussRepeaterNoGo

/-- `T₁ ⊗ ⋯ ⊗ T_n`: the tensor product of `n` operators on `N` modes, an operator on the modes
`Fin n × Fin N`, `⟨u|⊗_i T_i|v⟩ = ∏_i ⟨u_i|T_i|v_i⟩`. -/
def tensorOps {n N : ℕ} (T : Fin n → OscillatorKernel (Fin N)) :
    OscillatorKernel (Fin n × Fin N) :=
  fun u v => ∏ i, T i (fun j => u (i, j)) (fun j => v (i, j))

/-- `P` is the `n`-fold tensor power `R^{⊗n}` of the `N`-mode instrument `R` with `K` real
records: an instrument with record strings in `(ℝ^K)^n` that equals `⊗_i R (x i)` on product
trace-class inputs, for almost every record string. -/
def IsTensorPowerInstr {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (n : ℕ)
    (P : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) →
      OscillatorKernel (Fin n × Fin N)) : Prop :=
  IsInstrument P ∧ ∀ T : Fin n → OscillatorKernel (Fin N), (∀ i, IsTraceClass (T i)) →
    ∀ᵐ x, P x (tensorOps T) = tensorOps (fun i => R (x i) (T i))

/-- The entanglement fidelity `⟨Φ_d|(id ⊗ Λ)(|Φ_d⟩⟨Φ_d|)|Φ_d⟩ = d⁻² Σ_{i,j} ⟨i|Λ(|i⟩⟨j|)|j⟩`
(real part) of a map `Λ` on `d × d` matrices. -/
noncomputable def entFidelity {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ i, ∑ j, (Λ (Matrix.single i j 1) i j).re) / (d : ℝ) ^ 2

/-- An `(n, d, ε)` quantum code for the instrument `R`: an encoder `E` (CPTP, no energy
constraint), the `n`-fold instrument `P = R^{⊗n}`, and decoders `D x` (CPTP for every record
string `x`), with integrable record-wise entanglement fidelity of average at least `1 − ε`. -/
def IsCode {N K : ℕ} (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (n d : ℕ) (ε : ℝ) : Prop :=
  ∃ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
    (P : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) →
      OscillatorKernel (Fin n × Fin N))
    (D : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
    IsTraceClassChannel E ∧ IsTensorPowerInstr R n P ∧ (∀ x, IsTraceClassChannel (D x)) ∧
      Integrable (fun x => entFidelity (fun M => D x (P x (E M)))) ∧
      1 - ε ≤ ∫ x, entFidelity (fun M => D x (P x (E M)))

/-- `q` is an achievable rate of quantum communication over `R` (qubits per use): for every
`ε > 0` and `δ > 0`, for all large enough `n` there is an `(n, d, ε)` code with
`log₂ d ≥ n (q − δ)`. -/
def IsAchievableRate {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (q : ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ d : ℕ,
    (n : ℝ) * (q - δ) ≤ Real.logb 2 d ∧ IsCode R n d ε

/-- The quantum capacity `Q(R) = sup { q ≥ 0 : q achievable } ∈ [0, ∞]` of the instrument `R`
(classical records delivered to the receiver), in qubits per use, with unconstrained input
energy. -/
noncomputable def quantumCapacity {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) : ℝ≥0∞ :=
  ⨆ (q : ℝ≥0) (_ : IsAchievableRate R q), (q : ℝ≥0∞)

end GaussRepeaterNoGo


