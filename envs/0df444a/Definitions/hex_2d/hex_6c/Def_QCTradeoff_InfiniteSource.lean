-- Prove2me | Definitions.hex_2d.hex_6c.Def_QCTradeoff_InfiniteSource
-- name    : QCTradeoff_InfiniteSource
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:36.644005+00:00
-- url     : https://prove2.me/theorems/2d6cc9c3-3a8a-50c3-85ce-2047a20601f1
-- title:
--   Infinite sources $(\Omega,P,\phi)$: codes, $Q^*(R)$, $S(A:C)$ as a KL divergence, disintegrated $S(A:B|C)$, $M(E,R)$, AVS versions, fine partitions and $T^Z_{P,\delta}$
-- statement:
--   A **source** $(\Omega,P,\phi)$ is a measurable space $\Omega$, a probability measure $P$ and a measurable map $\omega\mapsto\phi_\omega$ into the pure states $|v\rangle\langle v|$ on $\mathbb C^H$ ($H$ finite). The block state is $\phi_{\omega_1\dots\omega_n}=\phi_{\omega_1}\otimes\cdots\otimes\phi_{\omega_n}$ and $F(\Phi,\rho)=\mathrm{Tr}(\Phi\rho)$ for pure $\Phi$.
--
--   A **code** of block length $n$ (Eqs. (128)-(131)) has a finite classical register $\Omega_C$ of size $d_C$, a quantum register of dimension $d_B$, a measurable classical-quantum encoding $\bar\omega\mapsto\sum_jp(j|\bar\omega)\,\omega_{\bar\omega,j}\otimes|j\rangle\langle j|$ of $\bar\omega\in\Omega^n$, and a CPTP decoder $D$. Its fidelity under a measure $\mu$ on $\Omega^n$ is $\int\mu(d\bar\omega)F(\phi_{\bar\omega},(D\circ E)(\bar\omega))$ (Eq. (132) with $\mu=P^{\otimes n}$, Eq. (157) with $\mu=P_1\otimes\cdots\otimes P_n$). Compressibility and $Q^*(R)$ are as in Definitions 2.4-2.5 with this fidelity; $Q^*(R,\mathcal P)$ requires the fidelity for every product $P_1\otimes\cdots\otimes P_n$ with $P_k\in\mathcal P$.
--
--   A **classical encoding** $p:\Omega_A\to\Omega_C$ is a Markov kernel into an arbitrary measurable space $\Omega_C$. With $\mu=P\otimes p$ on $\Omega\times\Omega_C$ and $q$ its marginal on $\Omega_C$:
--   - $S(A:C)=D(\mu\,\|\,P\otimes q)$ in bits, $=\infty$ when $\mu$ has no density (Eq. (137));
--   - $S(A:B|C)=\int q(dj)\,S\big(\int q(d\omega|j)|\phi_\omega\rangle\langle\phi_\omega|\big)$, where the conditional average state is the barycenter of the conditional law of $\phi_\omega$ given $j$ (the disintegration of the joint law of $(j,\phi_\omega)$).
--
--   $M(E,R)=\inf_p\{S(A:B|C):S(A:C)\le R\}$ (Theorem 10.1). $\mathrm{conv}(\mathcal P)$ is the set of finite mixtures $\sum_kw_kP_k$ with $P_k\in\mathcal P$, and $M(\mathcal P,R)=\sup_{P\in\mathrm{conv}(\mathcal P)}M((\Omega,P,\phi),R)$ (Theorem 10.5).
--
--   A measurable coarse-graining $T:\Omega\to\{1,\dots,m'\}$ (Eq. (150)), i.e. a partition $Z=\{Z_i=T^{-1}(i)\}$, is **$\epsilon$-fine** if it corresponds to an $\epsilon$-fine partition of the state space: every piece is nonempty and $Z_i=\phi^{-1}(S_i)$ for pairwise disjoint Borel sets $S_i$ of matrices, every state in $S_i$ lying within trace distance $\epsilon$ of one state $\sigma_i$. With $\hat P(i)=P(Z_i)$, $T^Z_{P,\delta}=\bigcup_{I\in T_{\hat P,\delta}}Z_{i_1}\times\cdots\times Z_{i_n}$ (Eq. (140)).
--
--   **Formalization Note** (i) The Markov-kernel encoder $\Omega^n\to S(H_B)\times\Omega_C$ of Eq. (128) enters the fidelity (131)-(132) only through its barycentric classical-quantum state, because $D$ is linear. A code is therefore recorded by that measurable cq state (the kernel $p(j|\bar\omega)\,\delta_{\omega_{\bar\omega,j}}$ recovers it). (ii) Matrices are integrated and disintegrated as functions $H\to H\to\mathbb C$, a Polish space, via `Measure.condKernel`. The conditional law of the state given $j$ exists without assumptions on $\Omega$ and gives the paper's $\int q(d\omega|j)\phi_\omega$. (iii) $S(A:C)$, $S(A:B|C)$, $M$ and $M(\mathcal P,R)$ take values in $[0,\infty]$ (`klDiv` in nats divided by $\ln2$; a lower Lebesgue integral), so no junk value from non-integrability arises. (iv) Measurability of $\phi$ and of the code is part of the hypotheses or of the structure, so `Measure.map` and the Bochner integral of the bounded fidelity are meaningful.
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Section 10, pp. 37-43, Eqs. (128)-(140), (150), (157)-(158); Theorem 10.1, p. 39

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option autoImplicit false

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-!
Infinite source ensembles (Hayden, Jozsa, Winter, *Trading quantum for classical resources in
quantum data compression*, arXiv:quant-ph/0204038v1, Section 10, pp. 37-43, Eqs. (128)-(140),
(157)-(158); Theorem 10.1, p. 39).

A source is `(Ω, P, ϕ)`: a measurable space `Ω`, a probability measure `P` and a measurable map
`ϕ` from `Ω` into the pure states (rank-one projectors) on `ℂ^H`, `H` finite. Matrices on `ℂ^H` are
also viewed as plain functions `H → H → ℂ` (a Polish space with its Borel structure) to integrate
and disintegrate them.
-/

namespace QCTradeoff

/-- `ϕ : Ω → S(ℂ^H)` is a **pure-state source map**: every `ϕ ω` is a pure state `|v⟩⟨v|` with `v` a
unit vector, and `ω ↦ ϕ ω` is measurable (entrywise, i.e. Borel measurable into the matrices). -/
def IsPureSourceMap {Ω H : Type} [MeasurableSpace Ω] [Fintype H] (ϕ : Ω → Matrix H H ℂ) : Prop :=
  (∀ ω, ∃ v : H → ℂ, IsUnitVec v ∧ ϕ ω = proj v) ∧ ∀ a b, Measurable fun ω => ϕ ω a b

/-- The block state `ϕ_{ω₁⋯ωₙ} = ϕ_{ω₁} ⊗ ⋯ ⊗ ϕ_{ωₙ}` on `(ℂ^H)^{⊗n}`. -/
def blockProj {Ω H : Type} {n : ℕ} (ϕ : Ω → Matrix H H ℂ) (x : Fin n → Ω) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  fun a b => ∏ k, ϕ (x k) (a k) (b k)

/-- The fidelity `F(Φ, ρ) = Tr(Φ ρ)` of a state `ρ` with a pure state `Φ = |v⟩⟨v|` (Eq. (7)). -/
noncomputable def fidProj {K : Type} [Fintype K] (Φ ρ : Matrix K K ℂ) : ℝ :=
  (Φ * ρ).trace.re

/-- A **visible code for an infinite source** of block length `n` (Eqs. (128)-(131)): a finite
classical register `Fin d_C`, a quantum register `Fin d_B`, a measurable classical-quantum encoding
`ω̄ ↦ ∑_j p(j|ω̄) ω_{ω̄,j} ⊗ |j⟩⟨j|` of `ω̄ ∈ Ωⁿ` and a CPTP decoder. The Markov-kernel encoder
`E : Ωⁿ → S(H_B) × Ω_C` of Eq. (128) enters the fidelity (131)-(132) only through its barycentric
classical-quantum state, which is what is recorded here. -/
structure InfCode (Ω H : Type) [MeasurableSpace Ω] [Fintype H] [DecidableEq H] (n : ℕ) where
  /-- Dimension of the quantum register. -/
  dB : ℕ
  /-- Dimension of the (finite) classical register `Ω_C`. -/
  dC : ℕ
  /-- The classical-quantum encoding of every `ω̄ ∈ Ωⁿ`. -/
  enc : CQEncoder (Fin n → Ω) (Fin dB) (Fin dC)
  /-- The CPTP decoder. -/
  dec : WildeQIT.QChannel (Fin dB × Fin dC) (Fin n → H)
  /-- The encoder outputs are classical-quantum states. -/
  enc_valid : enc.IsValid
  /-- `ω̄ ↦ p(j|ω̄)` is measurable. -/
  meas_ch : ∀ j, Measurable fun x => enc.ch x j
  /-- `ω̄ ↦ ω_{ω̄,j}` is measurable (entrywise). -/
  meas_ω : ∀ j a b, Measurable fun x => enc.ω x j a b

/-- The pointwise fidelity `F(ϕ_{ω̄}, (D ∘ E)(ω̄))` of an infinite-source code. -/
noncomputable def InfCode.ptFid {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    {n : ℕ} (c : InfCode Ω H n) (ϕ : Ω → Matrix H H ℂ) (x : Fin n → Ω) : ℝ :=
  fidProj (blockProj ϕ x) (c.dec.apply (c.enc.state x))

/-- The average fidelity `∫ μ(dω̄) F(ϕ_{ω̄}, (D ∘ E)(ω̄))` of an infinite-source code under a measure
`μ` on `Ωⁿ` (Eq. (132) with `μ = P^{⊗n}`; Eq. (157) with `μ = P_1 ⊗ ⋯ ⊗ P_n`). -/
noncomputable def InfCode.avgFid {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    {n : ℕ} (c : InfCode Ω H n) (ϕ : Ω → Matrix H H ℂ) (μ : Measure (Fin n → Ω)) : ℝ :=
  ∫ x, c.ptFid ϕ x ∂μ

/-- The classical rate `(1/n) log₂ d_C`. -/
noncomputable def InfCode.csupp {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    {n : ℕ} (c : InfCode Ω H n) : ℝ :=
  Real.logb 2 c.dC / n

/-- The quantum rate `(1/n) log₂ d_B`. -/
noncomputable def InfCode.qsupp {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    {n : ℕ} (c : InfCode Ω H n) : ℝ :=
  Real.logb 2 c.dB / n

/-- Compressibility of the infinite source `(Ω, P, ϕ)` to `R` bits plus `Q` qubits per signal
(Definition 2.4 with the fidelity condition (132)). -/
def InfCanCompress {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H] (P : Measure Ω)
    (ϕ : Ω → Matrix H H ℂ) (R Q : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n > N, ∃ c : InfCode Ω H n,
    1 - ε ≤ c.avgFid ϕ (Measure.pi fun _ : Fin n => P) ∧ c.csupp ≤ R + δ ∧ c.qsupp ≤ Q + δ

/-- `Q*(R)` of the infinite source (Section 10, Theorem 10.1). -/
noncomputable def QstarInf {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (P : Measure Ω) (ϕ : Ω → Matrix H H ℂ) (R : ℝ) : ℝ :=
  sInf {Q : ℝ | InfCanCompress P ϕ R Q}

/-- A **classical encoding** `p : Ω_A → Ω_C` of an infinite source (p. 39): a Markov kernel from `Ω`
into an arbitrary measurable space `Ω_C` (not necessarily finite, Theorem 10.1). -/
structure ClassicalEnc (Ω : Type) [MeasurableSpace Ω] where
  /-- The classical alphabet `Ω_C`. -/
  ΩC : Type
  /-- Its σ-algebra. -/
  [mC : MeasurableSpace ΩC]
  /-- The Markov kernel `p(·|ω)`. -/
  κ : Kernel Ω ΩC
  /-- `p` is a Markov kernel. -/
  [markov : IsMarkovKernel κ]

attribute [instance] ClassicalEnc.mC ClassicalEnc.markov

/-- `S(A : C) = D(µ ‖ P ⊗ q)` in bits (Theorem 10.1, Eq. (137)): the Kullback-Leibler divergence of
the joint law `µ = P ⊗ p` on `Ω × Ω_C` from the product of its marginals `P` and `q = p ∘ P`, with
value `∞` when `µ` has no density. -/
noncomputable def infAC {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (e : ClassicalEnc Ω) :
    ℝ≥0∞ :=
  InformationTheory.klDiv (P ⊗ₘ e.κ) (P.prod (e.κ ∘ₘ P)) / ENNReal.ofReal (Real.log 2)

/-- The joint law of `(j, ϕ_ω)` on `Ω_C × S(ℂ^H)` induced by `P` and the kernel. -/
noncomputable def jointJState {Ω H : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ϕ : Ω → Matrix H H ℂ) (e : ClassicalEnc Ω) : Measure (e.ΩC × (H → H → ℂ)) :=
  (P ⊗ₘ e.κ).map (fun x => (x.2, fun a b => ϕ x.1 a b))

/-- The joint law of `(j, ϕ_ω)` is a finite measure (a push-forward of the finite measure
`P ⊗ p`). -/
instance jointJState.isFinite {Ω H : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ϕ : Ω → Matrix H H ℂ) (e : ClassicalEnc Ω) :
    IsFiniteMeasure (jointJState P ϕ e) := by
  unfold jointJState
  infer_instance

/-- `S(A : B|C) = ∫ q(dj) S(∫ q(dω|j) |ϕ_ω⟩⟨ϕ_ω|)` in bits (Theorem 10.1): the conditional law of the
state `ϕ_ω` given `j` is the disintegration (`Measure.condKernel`) of the joint law of `(j, ϕ_ω)`,
its barycenter is the conditional average state, and the entropies are integrated against the law
`q` of `j` (a lower Lebesgue integral in `[0, ∞]`). -/
noncomputable def infABgC {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ϕ : Ω → Matrix H H ℂ) (e : ClassicalEnc Ω) : ℝ≥0∞ :=
  ∫⁻ j, ENNReal.ofReal (ShadowTomography.QuantumLB.vnEntropy
      (Matrix.of (∫ σ, σ ∂((jointJState P ϕ e).condKernel j))))
    ∂(jointJState P ϕ e).fst

/-- **`M(E, R)` of an infinite source** (Theorem 10.1): the infimum, in `[0, ∞]`, of `S(A : B|C)` over
all classical encodings `p : Ω_A → Ω_C` with `S(A : C) ≤ R`. -/
noncomputable def MInf {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ϕ : Ω → Matrix H H ℂ) (R : ℝ) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ e : ClassicalEnc Ω, infAC P e ≤ ENNReal.ofReal R ∧ x = infABgC P ϕ e}

/-- AVS compressibility of an infinite source `(Ω, PS, ϕ)` (Eq. (157)): the fidelity condition holds
for every product `P_1 ⊗ ⋯ ⊗ P_n` with all `P_k ∈ PS`. -/
def InfAVSCanCompress {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (PS : Set (Measure Ω)) (ϕ : Ω → Matrix H H ℂ) (R Q : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n > N, ∃ c : InfCode Ω H n,
    (∀ Ps : Fin n → Measure Ω, (∀ k, Ps k ∈ PS) → 1 - ε ≤ c.avgFid ϕ (Measure.pi Ps)) ∧
    c.csupp ≤ R + δ ∧ c.qsupp ≤ Q + δ

/-- `Q*(R, PS)` of an infinite AVS (Section 10.3). -/
noncomputable def QstarInfAVS {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (PS : Set (Measure Ω)) (ϕ : Ω → Matrix H H ℂ) (R : ℝ) : ℝ :=
  sInf {Q : ℝ | InfAVSCanCompress PS ϕ R Q}

/-- The convex hull `conv(PS)` of a set of measures: all finite mixtures `∑_k w_k P_k` with
`P_k ∈ PS`, `w_k ≥ 0`, `∑ w_k = 1`. -/
def measConvHull {Ω : Type} [MeasurableSpace Ω] (PS : Set (Measure Ω)) : Set (Measure Ω) :=
  {μ | ∃ (K : ℕ) (w : Fin K → ℝ≥0) (Q : Fin K → Measure Ω), ∑ k, w k = 1 ∧ (∀ k, Q k ∈ PS) ∧
    μ = ∑ k, (w k : ℝ≥0∞) • Q k}

/-- **`M(PS, R) = sup_{P ∈ conv(PS)} M((Ω, P, ϕ), R)`** (Theorem 10.5), in `[0, ∞]`. -/
noncomputable def MInfAVS {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (PS : Set (Measure Ω)) (ϕ : Ω → Matrix H H ℂ) (R : ℝ) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ μ ∈ measConvHull PS, ∃ _ : IsProbabilityMeasure μ, x = MInf μ ϕ R}

/-- The density matrices on `ℂ^K`, `S(ℂ^K)`. -/
def stateSpace (K : Type) [Fintype K] : Set (Matrix K K ℂ) :=
  {ρ | IsDensity ρ}

/-- A measurable coarse-graining `T : Ω → {1, …, m'}` (Eq. (150)), i.e. a partition
`Z = {Z_i = T⁻¹(i)}` of `Ω` into `m'` measurable pieces, is **`ε`-fine for `ϕ`** (Lemma 10.2 and the
discussion after it, p. 40): it **corresponds to an `ε`-fine partition of the state space**, i.e.
there are pairwise disjoint Borel sets `S_i` of matrices (the cells of Lemma 10.2 that meet the image
of `ϕ`) with `Z_i = ϕ⁻¹(S_i)`, each of radius at most `ε` around a state `σ_i` (every state in `S_i`
lies within trace distance `ε` of `σ_i`); every piece `Z_i` is nonempty. -/
def IsFinePartition {Ω H : Type} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    (ϕ : Ω → Matrix H H ℂ) (ε : ℝ) {m' : ℕ} (T : Ω → Fin m') : Prop :=
  Measurable T ∧ (∀ i, ∃ ω, T ω = i) ∧
    ∃ S : Fin m' → Set (H → H → ℂ), (∀ i, MeasurableSet (S i)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (∀ ω i, T ω = i ↔ (fun a b => ϕ ω a b) ∈ S i) ∧
      ∀ i, ∃ σ : Matrix H H ℂ, IsDensity σ ∧
        ∀ ρ ∈ S i, IsDensity (Matrix.of ρ) → WildeQIT.traceNorm (Matrix.of ρ - σ) ≤ ε

/-- The typical set `T^Z_{P,δ} = ⋃_{I ∈ T_{P̂,δ}} Z_{i₁} × ⋯ × Z_{iₙ}` (Eq. (140)), with
`P̂(i) = P(Z_i)` the contracted distribution. -/
def typicalZ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {m' : ℕ} (T : Ω → Fin m') (n : ℕ)
    (δ : ℝ) : Set (Fin n → Ω) :=
  {x | (fun k => T (x k)) ∈ typicalSet (fun i => P.real (T ⁻¹' {i})) n δ}

end QCTradeoff


