-- Prove2me | Definitions.hex_80.hex_07.Def_WSSRobust_Basic
-- name    : WSSRobust_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:30.549368+00:00
-- url     : https://prove2.me/theorems/800798a4-f9f3-5893-ad7b-502429914b2e
-- title:
--   States, trace distance, sorted spectrum, the weak Schur sampling outcome law, $\eta(n,d)$, product channels $\mathcal C^\otimes_\varepsilon$ and robustness (Definition 6)
-- statement:
--   Operators on $(\mathbb C^d)^{\otimes n}$ are complex matrices indexed by $[d]^n$; a **state** is a positive semidefinite matrix of trace $1$.
--
--   - **Trace distance** $T(\sigma,\rho)=\tfrac12\|\sigma-\rho\|_1$, and $\tfrac12\|q-q'\|_1$ on $\mathbb R^d$.
--   - $\operatorname{spec}(\rho)\in\mathbb R^d$: the eigenvalues of a state in non-increasing order.
--   - The **estimate** $\hat p=\lambda/n$ (row lengths of $\lambda$ over $n$, padded with zeros to length $d$) and the **loss** $L(\lambda)=\tfrac12\|\lambda/n-q\|_1$.
--   - **Outcome law** of weak Schur sampling, eq. (4): $P(\lambda;\omega)=\operatorname{Tr}[\Pi_\lambda\omega]$ for partitions $\lambda\vdash n$ with at most $d$ parts, $\Pi_\lambda$ the projector onto the $\lambda$-isotypic block. $\mathbb E^\omega_{\rm meas}[F]=\sum_\lambda F(\lambda)P(\lambda;\omega)$ (eq. (13)), with $\Pr^\omega_{\rm meas}$ and $\operatorname{Var}^\omega_{\rm meas}$ defined from it.
--   - **Product inputs** $\bigotimes_{i=1}^n\sigma_i$, and **noiseless error** $\eta(n,d)=\sup_\varsigma\mathbb E^{\varsigma^{\otimes n}}_{\rm meas}[\tfrac12\|\lambda/n-\operatorname{spec}\varsigma\|_1]$ over all states $\varsigma$ on $\mathbb C^d$ (eq. (10)).
--   - **Admissible channels**, eq. (12): $E_i$ a quantum channel (CPTP) with $T(E_i(\rho),\rho)\le\varepsilon$. $\mathcal C^\otimes_\varepsilon$ consists of the global channels $E=E_1\otimes\cdots\otimes E_n$ with every factor admissible, and the admissible inputs are the states $E(\rho^{\otimes n})$.
--   - **Robustness** (Definition 6): $\lambda/n$ is robust with floor $f$ and term $g$ if, for every $d$, $n\ge1$, $\varepsilon\ge0$ and state $\rho$, $\sup_{E\in\mathcal C^\otimes_\varepsilon}\mathbb E^{E(\rho^{\otimes n})}_{\rm meas}[\tfrac12\|\hat p-\operatorname{spec}\rho\|_1]\le f(\varepsilon)+g(n,d,\varepsilon)$; moreover $f(\varepsilon)\to0$ as $\varepsilon\to0$, and $g(n,d,\varepsilon)\to0$ as $n\to\infty$ for each $d$ and each $\varepsilon>0$.
--
--   **Formalization Note** The registers are `Fin n → Fin d`, the convention of the published `piKron`. Rows and coordinates are $0$-based: Lean's index $k$ is the paper's $k+1$. $\Pi_\lambda$ is the published `isotypicProjector`, and probabilities take the real part of the trace (`effectProb`). `spec` picks the unique non-increasing spectrum through the published `IsSpectrumOf`, which exists for every state. Off states (never used) its value is $0$. $\eta$ is a real supremum over the subtype of density matrices. The set is nonempty for $d\ge1$ and its values lie in $[0,1]$, so the supremum is the paper's. A supremum bound in Definition 6 is written as a bound for every admissible channel family; the two are equivalent. The limit $\varepsilon\to0$ is taken from the right ($\varepsilon\ge0$).
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, §2.1 (p. 7), §2.3 (p. 8, eq. (4)), Lemma 4 (p. 9, eq. (10)), §3.1 (p. 9, eqs. (11)–(13)), Definition 6 (p. 9, eq. (14))

import Mathlib
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_92.hex_de.Def_QAlgorithms_Defs_GradientMethods
import Definitions.hex_ef.hex_da.Def_KWSpectrum_Estimator_Model

noncomputable section

open scoped Matrix Topology
open Filter

/-!
# Weak Schur sampling under noisy inputs: states, the outcome law, η(n,d), product noise

Visnevskyi–Mančinska, *Robustness of quantum spectrum estimation: weak Schur sampling under
noisy inputs*, arXiv:2610.03582v3, §2.1 (p. 7), §2.3 (p. 8, eq. (4)), Lemma 4 (p. 9, eq. (10)),
§3.1 (p. 9, eqs. (11)–(13)) and Definition 6 (p. 9, eq. (14)).

`n` registers of local dimension `d`: an operator on `(ℂ^d)^{⊗n}` is a complex matrix indexed by
`Fin n → Fin d` (the same index convention as the published `QAlgorithms.piKron`). Rows of
partitions and coordinates of spectra are `0`-based (`Fin d`): Lean's index `k` is the paper's
`k + 1`.
-/

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Operators on `n` registers of local dimension `d`, i.e. on `(ℂ^d)^{⊗n}`. -/
abbrev Op (d n : ℕ) := Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ

/-- §2.1, p. 7: the trace distance `T(σ, ρ) = ½‖σ − ρ‖₁` (`‖·‖₁` the trace norm, the published
`QAlgorithms.traceNorm`, `Re Tr √(X†X)`). -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (σ ρ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (σ - ρ) / 2

open Classical in
/-- §2.1, p. 7: `spec(ρ) ∈ ℝ^d`, the eigenvalues of the state `ρ` in non-increasing order:
the unique antitone vector `r` with `ρ = U diag(r) U†` for a unitary `U` (published
`KWSpectrum.Estimator.IsSpectrumOf`, which also records `r ≥ 0`, `Σ r = 1`; such an `r` exists
and is unique for every state). Off states (never used) the value is `0`. -/
def spec {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Fin d → ℝ :=
  if h : ∃ r, KWSpectrum.Estimator.IsSpectrumOf ρ r then h.choose else 0

/-- §2.1, p. 7: the distance `½‖q − q'‖₁` on `ℝ^d` (total variation on probability vectors). -/
def tvDist {d : ℕ} (q q' : Fin d → ℝ) : ℝ := (∑ i, |q i - q' i|) / 2

/-- §2.3, p. 8: the spectrum estimate `p̂ = λ/n`, the row lengths of `λ` divided by `n`,
zero-padded to length `d` (published `KWSpectrum.Estimator.youngFrac`). -/
def estimate {d n : ℕ} (lam : Partition d n) : Fin d → ℝ :=
  KWSpectrum.Estimator.youngFrac lam

/-- The loss `L(λ) = ½‖λ/n − q‖₁` of the outcome `λ` against a vector `q ∈ ℝ^d`
(p. 13, proof of Theorem 15, with `q = p = spec ρ`; Lemma 12(ii) with any `q`). -/
def loss {d n : ℕ} (q : Fin d → ℝ) (lam : Partition d n) : ℝ := tvDist (estimate lam) q

/-- §2.3, p. 8, eq. (4): the outcome law of weak Schur sampling,
`P(λ; ω) = Tr[Π_λ ω]` (real part), with `Π_λ` the `λ`-isotypic projector of the permutation
action on `(ℂ^d)^{⊗n}` (published `QAlgorithms.Schur.isotypicProjector`). -/
def outcomeProb {d n : ℕ} (ω : Op d n) (lam : Partition d n) : ℝ :=
  effectProb (isotypicProjector lam) ω

/-- §3.1, p. 9, eq. (13): `E^ω_meas[F(λ)] = Σ_λ F(λ) P(λ; ω)`, the expectation over the
measurement outcome for the fixed input `ω` (a finite sum over partitions of `n` with at most
`d` parts). -/
def expMeas {d n : ℕ} (ω : Op d n) (F : Partition d n → ℝ) : ℝ :=
  ∑ lam, F lam * outcomeProb ω lam

open Classical in
/-- `Pr^ω_meas[E] = Σ_{λ ∈ E} P(λ; ω)`, the probability of an outcome event for the input `ω`. -/
def probMeas {d n : ℕ} (ω : Op d n) (E : Partition d n → Prop) : ℝ :=
  ∑ lam, if E lam then outcomeProb ω lam else 0

/-- `Var^ω_meas(F(λ)) = E^ω_meas[F²] − (E^ω_meas[F])²` (Appendix B.2, p. 25). -/
def varMeas {d n : ℕ} (ω : Op d n) (F : Partition d n → ℝ) : ℝ :=
  expMeas ω (fun lam => F lam ^ 2) - expMeas ω F ^ 2

/-- §3.1, p. 9, eq. (11): the product input `⊗_{i=1}^n σ_i` (Kronecker product of a family of
`d × d` matrices indexed by `Fin n`); for a constant family it is the published `piKron n σ`. -/
def prodState {d n : ℕ} (σ : Fin n → Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  Matrix.of fun x y => ∏ i, σ i (x i) (y i)

/-- Lemma 4, p. 9, eq. (10): the noiseless expected error
`η(n, d) = sup_ς E^{ς^{⊗n}}_meas[½‖λ/n − spec ς‖₁]`, the supremum over all states `ς` on `ℂ^d`
(a real supremum over the subtype of density matrices; the values lie in `[0, 1]`). -/
def eta (n d : ℕ) : ℝ :=
  ⨆ ς : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς},
    expMeas (piKron n ς.1) (loss (spec ς.1))

/-- §3.1, p. 9, eq. (12): a factor `E_i` of an admissible global channel: a quantum channel
(published `QAlgorithms.IsChannel`: a finite normalized Kraus family, i.e. CPTP) with
`T(E_i(ρ), ρ) ≤ ε`. -/
def IsAdmissibleChannel {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ)
    (E : Superop (Fin d) (Fin d)) : Prop :=
  IsChannel E ∧ traceDist (E ρ) ρ ≤ ε

/-- §3.1, p. 9, eqs. (11)–(12): `E(ρ^{⊗n})` for the global channel `E = E_1 ⊗ ⋯ ⊗ E_n`
(published `QAlgorithms.piSuperop`, the tensor product of superoperators). The class `C⊗_ε` is
the set of families `Φ` with every `Φ i` admissible (`IsAdmissibleChannel ρ ε`). -/
def channelOutput {d n : ℕ} (Φ : Fin n → Superop (Fin d) (Fin d))
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  piSuperop Φ (piKron n ρ)

/-- §3.1, p. 9, eq. (12): the inputs `E(ρ^{⊗n})`, `E ∈ C⊗_ε`, admissible for the target `ρ`. -/
def productClass {d : ℕ} (n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Set (Op d n) :=
  {ω | ∃ Φ : Fin n → Superop (Fin d) (Fin d),
    (∀ i, IsAdmissibleChannel ρ ε (Φ i)) ∧ ω = channelOutput Φ ρ}

/-- Definition 6, p. 9, eq. (14): the spectrum estimator `λ/n` of weak Schur sampling is robust
to `ε`-perturbations with floor `f` and statistical term `g`: for every `d`, every `n ≥ 1`,
every `ε ≥ 0` and every state `ρ` on `ℂ^d`,
`sup_{E ∈ C⊗_ε} E^{E(ρ^{⊗n})}_meas[½‖p̂ − p‖₁] ≤ f(ε) + g(n, d, ε)` (`p = spec ρ`), where
`f(ε) → 0` as `ε → 0` (`ε ≥ 0`) and `g(n, d, ε) → 0` as `n → ∞` for each fixed `d` and
`ε > 0`. The supremum bound is written as a bound on every admissible channel. -/
def IsRobustWith (f : ℝ → ℝ) (g : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ (d n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 ≤ ε →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
      ∀ Φ : Fin n → Superop (Fin d) (Fin d), (∀ i, IsAdmissibleChannel ρ ε (Φ i)) →
        expMeas (channelOutput Φ ρ) (loss (spec ρ)) ≤ f ε + g n d ε) ∧
    Tendsto f (𝓝[≥] 0) (𝓝 0) ∧
    ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => g n d ε) atTop (𝓝 0)

/-- Sanity check: the trace distance of a matrix to itself is `0`. -/
example {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : traceDist ρ ρ = 0 := by
  simp [traceDist, traceNorm]

/-- Sanity check: a constant product is the tensor power. -/
example {d n : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ) : prodState (fun _ : Fin n => σ) = piKron n σ := by
  rfl

end WSSRobust


