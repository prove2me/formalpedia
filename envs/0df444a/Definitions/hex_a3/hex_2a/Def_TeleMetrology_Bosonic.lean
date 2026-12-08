-- Prove2me | Definitions.hex_a3.hex_2a.Def_TeleMetrology_Bosonic
-- name    : TeleMetrology_Bosonic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:04.561023+00:00
-- url     : https://prove2.me/theorems/a32a172a-fb74-57d7-907a-622b7bd7f71c
-- title:
--   Bosonic systems: Fock space, Kraus channels, displacements, joint covariance, TMSV $\Phi^\mu$, Choi-approximating states, energy-bounded protocols, adaptive QFI, $p_{err}$
-- statement:
--   * The Fock basis of $m$ modes is indexed by occupation numbers $x\in\mathbb N^m$; a register is a $k$-dimensional system with $M$ modes. Operators are infinite matrices.
--   * A **channel** is given by Kraus operators $K_k$ ($k\in\mathbb N$) with $\sum_kK_k^\dagger K_k=I$, acting as $\rho\mapsto\sum_kK_k\rho K_k^\dagger$; $\mathrm{id}_R\otimes\mathcal E$ has Kraus operators $I_R\otimes K_k$.
--   * **Displacement** $D(\alpha)=\otimes_j\exp(\alpha_ja_j^\dagger-\bar\alpha_ja_j)$, $\alpha\in\mathbb C^m$, with $\langle i|D(\alpha)|j\rangle=e^{-|\alpha|^2/2}\sum_{l\le\min(i,j)}\frac{\sqrt{i!j!}}{l!(i-l)!(j-l)!}\alpha^{i-l}(-\bar\alpha)^{j-l}$ per mode.
--   * A family of channels from $m$ to $m'$ modes is **jointly displacement-covariant** if for every $D(\alpha)$ one unitary $V$ satisfies $\mathcal E_t(D\rho D^\dagger)=V\mathcal E_t(\rho)V^\dagger$ for all members and states.
--   * $\Phi^\mu$: $m$ two-mode squeezed vacua with local variance $\mu$ (vacuum $1/2$), $|\Phi^\mu\rangle=\prod_j\sqrt{1-q^2}\sum_nq^n|n\rangle|n\rangle$, $q^2=(\mu-\tfrac12)/(\mu+\tfrac12)$ (covariance matrix of Eq. (75) at $\eta=1,\bar n_T=0$); the **Choi-approximating state** is $\rho^\mu_{\mathcal E}=(I\otimes\mathcal E)(\Phi^\mu)$.
--   * A **bosonic adaptive protocol** with $n$ probings is as in the finite case with registers of finitely many modes and a finite-dimensional factor and all operations given by Kraus operators; it is **energy-bounded** for a family if for every member a finite $N$ (which may depend on the member) bounds the mean total photon number of the register state fed into every probing.
--   * $\operatorname{Tr}(\hat N\rho)\in[0,\infty]$ is the mean photon number of an $m$-mode operator; a channel **preserves finite energy** if it maps density operators of finite mean photon number to operators of finite mean photon number.
--   * The **bosonic adaptive QFI** is the supremum of the fidelity-form QFI of the output over valid energy-bounded protocols; the **bosonic $p_{err}$** is the infimum of Eq. (11) over valid protocols energy-bounded for both channels.
--   * **Characteristic function** $\chi_\rho(\alpha)=\operatorname{Tr}(\rho D(\alpha))$.
--
--   **Formalization Note** Every channel between separable Hilbert spaces has a countable Kraus decomposition, so Kraus families describe all bosonic channels and all register operations. The paper bounds the energy of all register states by one N(n) 'for any θ and µ'; bounding only the states fed into the probings, by a bound that may depend on the parameter value, admits more protocols and is what the simulation argument (27)-(33), (44) uses (it compares states at the parameter values involved only). A bound uniform over an unbounded parameter set would exclude the TMSV protocols themselves (for the additive-noise family w ∈ (0, ∞) the register energy after one probing grows with w).
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, p. 2; Sec. I, Eqs. (20)-(33), pp. 7-9; Eqs. (41)-(53), pp. 10-11; Eq. (75), p. 13; Eqs. (88)-(95), p. 15

import Mathlib
import Definitions.hex_5a.hex_1e.Def_TeleMetrology_Basic
import Definitions.hex_5a.hex_2f.Def_TeleMetrology_Operators

open Filter Topology MeasureTheory
open scoped ENNReal ComplexOrder

/-!
# Bosonic systems: Fock space, channels, displacements, TMSV states, energy-bounded protocols

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3:
teleportation unitaries at infinite dimension are displacement operators (p. 2); asymptotic Choi
matrices `ρ^µ_E = I ⊗ E(Φ^µ)` on two-mode squeezed vacua `Φ^µ`, and asymptotic functionals
`f(ρ0, ρ1) := lim_µ f(ρ^µ_0, ρ^µ_1)` (p. 2); energy-bounded protocols (Sec. I, pp. 7–9,
Eqs. (20)–(33)); the bosonic adaptive QFI (Sec. II, Eqs. (41)–(53), pp. 10–11) and bosonic
discrimination (Sec. V, Eqs. (88)–(95), p. 15); the TMSV covariance matrix (Eq. (75), p. 13).

* `Fock m = Fin m → ℕ`: the Fock basis `|x⟩` (occupation numbers) of `m` bosonic modes.
  `Reg k M = Fin k × Fock M`: a register made of a `k`-dimensional system and `M` modes.
  Operators are infinite matrices (see `Operators`).
* A channel `ℓ²(ι) → ℓ²(ι')` is given by Kraus operators `K : ℕ → Matrix ι' ι ℂ` with
  `∑_k K_k† K_k = I` (`IsKraus`), acting as `ρ ↦ ∑_k K_k ρ K_k†` (`krausApply`); every channel
  between separable Hilbert spaces has such a (countable) Kraus decomposition. `ampK K` is
  `id_R ⊗ E` (Kraus operators `I_R ⊗ K_k`).
* `disp α` is the `m`-mode displacement operator `D(α) = ⊗_j exp(α_j a_j† − ᾱ_j a_j)`,
  `α ∈ ℂ^m`, by its Fock matrix elements
  `⟨i|D(α)|j⟩ = e^{−|α|²/2} ∑_{l ≤ min(i,j)} √(i! j!)/(l!(i−l)!(j−l)!) α^{i−l} (−ᾱ)^{j−l}`.
* `IsJointlyDispCovariant E`: for every displacement `D(α)` one unitary `V` with
  `E_t(D ρ D†) = V E_t(ρ) V†` for every member `t` and every state `ρ` (Eq. (2) with a
  `t`-independent `V`).
* `tmsv m µ` is `Φ^µ`, the product of `m` two-mode squeezed vacua (reference modes first) with
  local variance `µ` (vacuum covariance `1/2`): `|Φ^µ⟩ = ∏_j √(1−q²) ∑_n qⁿ |n⟩|n⟩`,
  `q = √((µ − 1/2)/(µ + 1/2))`, i.e. mean photon number `µ − 1/2` per mode, covariance matrix
  `[[µI, √(µ² − 1/4) Z], [√(µ² − 1/4) Z, µI]]` per pair (Eq. (75) at `η = 1`, `n̄_T = 0`).
* `choiMu µ E = (I ⊗ E)(Φ^µ)`: the Choi-approximating state `ρ^µ_E`.
* `bqfi Θ ρ θ`: the fidelity-form QFI (Eq. (1)) with the bosonic root fidelity `fidOp`.
* `BProtocol m m' n`: an adaptive protocol with `n` probings of a box from `m` modes to `m'`
  modes; registers `Reg (k i) (M i)`, initial state `ρ0` (register plus the first probe),
  operations `Λ i`, final operation `Λfin` (all given by Kraus operators); `output` as in the
  finite case (Eq. (25)).
* `regEnergy ρ = Tr(N̂ ρ) ∈ [0, ∞]`, `N̂` the total number operator of all register and probe
  modes. `EnergyBounded P E`: for every member `t` of the family some finite `N(t)` bounds the mean
  total photon number of the register state fed into every probing (p. 8: "Assume that the mean
  total number of photons in the states … is bounded by some large but finite value `N(n)`" —
  "since these are physical states, it is always possible to find such a common bound"; the
  proof, Eqs. (27)–(33), (44), uses the bound only at the parameter values it compares, and the
  bound may depend on the parameter, so that the TMSV protocols of families with an unbounded
  noise parameter, e.g. `w ∈ (0, ∞)`, belong to the class).
* `fockEnergy ρ = Tr(N̂ ρ) ∈ [0, ∞]` for an `m`-mode operator; `PreservesFiniteEnergy K`: the
  channel maps density operators of finite mean photon number to density operators of finite
  mean photon number (the paper's physical channels, p. 8).
* `bAdaptiveQFI`: supremum of `bqfi` of the output over valid energy-bounded protocols;
  `bErrProb`, `bperr`: Eq. (11) and its infimum over valid energy-bounded protocols.
* `charFun ρ α = Tr(ρ D(α))`: the characteristic function of an `m`-mode operator.
-/

noncomputable section

namespace TeleMetrology

open Matrix

/-- Fock basis of `m` bosonic modes (occupation numbers). -/
abbrev Fock (m : ℕ) := Fin m → ℕ

/-- A register: a `k`-dimensional system and `M` bosonic modes. -/
abbrev Reg (k M : ℕ) := Fin k × Fock M

/-- **Kraus operators of a channel**: `∑_k K_k† K_k = I` (the sum over `k` and the output index
converging for every pair of input basis vectors). -/
def IsKraus {ι ι' : Type} [DecidableEq ι] (K : ℕ → Matrix ι' ι ℂ) : Prop :=
  ∀ a b : ι, HasSum (fun p : ℕ × ι' => star (K p.1 p.2 a) * K p.1 p.2 b) (if a = b then 1 else 0)

/-- Action of the channel with Kraus operators `K`: `ρ ↦ ∑_k K_k ρ K_k†`. -/
def krausApply {ι ι' : Type} (K : ℕ → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι' ι' ℂ :=
  fun i j => ∑' k, opMul (opMul (K k) ρ) (K k)ᴴ i j

/-- `id_R ⊗ E`: Kraus operators `I_R ⊗ K_k` (the register `R` first). -/
def ampK {R ι ι' : Type} [DecidableEq R] (K : ℕ → Matrix ι' ι ℂ) :
    ℕ → Matrix (R × ι') (R × ι) ℂ :=
  fun k x y => if x.1 = y.1 then K k x.2 y.2 else 0

/-- Single-mode displacement operator `D(α) = exp(α a† − ᾱ a)` in the Fock basis. -/
def disp1 (α : ℂ) (i j : ℕ) : ℂ :=
  Complex.exp (-((Complex.normSq α : ℝ) : ℂ) / 2) *
    ∑ l ∈ Finset.range (min i j + 1),
      ((Real.sqrt ((i.factorial : ℝ) * (j.factorial : ℝ)) /
          ((l.factorial : ℝ) * ((i - l).factorial : ℝ) * ((j - l).factorial : ℝ)) : ℝ) : ℂ) *
        α ^ (i - l) * (-(star α)) ^ (j - l)

/-- `m`-mode displacement operator `D(α) = ⊗_j D(α_j)`. -/
def disp {m : ℕ} (α : Fin m → ℂ) : Matrix (Fock m) (Fock m) ℂ :=
  fun x y => ∏ j, disp1 (α j) (x j) (y j)

/-- **Joint teleportation covariance** of a family of bosonic channels (Kraus operators
`E t`): for every displacement `D(α)` one unitary `V` works for every member. -/
def IsJointlyDispCovariant {m m' : ℕ} {T : Type*} (E : T → ℕ → Matrix (Fock m') (Fock m) ℂ) :
    Prop :=
  ∀ α : Fin m → ℂ, ∃ V : Matrix (Fock m') (Fock m') ℂ, IsUnitaryOp V ∧ ∀ t ρ, IsDensityOp ρ →
    krausApply (E t) (opMul (opMul (disp α) ρ) (disp α)ᴴ) =
      opMul (opMul V (krausApply (E t) ρ)) Vᴴ

/-- Amplitude `⟨a, b|Ψ⟩` of a two-mode squeezed vacuum with local variance `µ`:
`√(1 − q²) qᵃ` if `a = b` (`q = √((µ − 1/2)/(µ + 1/2))`, `1 − q² = 1/(µ + 1/2)`), else `0`. -/
def tmsvCoeff (mu : ℝ) (a b : ℕ) : ℂ :=
  if a = b then
    ((Real.sqrt (1 / (mu + 1 / 2)) * Real.sqrt ((mu - 1 / 2) / (mu + 1 / 2)) ^ a : ℝ) : ℂ)
  else 0

/-- `Φ^µ`: `m` two-mode squeezed vacua, reference modes (first factor) paired with probe modes
(second factor). -/
def tmsv (m : ℕ) (mu : ℝ) : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ :=
  fun x y => (∏ j, tmsvCoeff mu (x.1 j) (x.2 j)) * star (∏ j, tmsvCoeff mu (y.1 j) (y.2 j))

/-- **Choi-approximating state** `ρ^µ_E = (I ⊗ E)(Φ^µ)`. -/
def choiMu {m m' : ℕ} (mu : ℝ) (K : ℕ → Matrix (Fock m') (Fock m) ℂ) :
    Matrix (Fock m × Fock m') (Fock m × Fock m') ℂ :=
  krausApply (ampK K) (tmsv m mu)

/-- Fidelity-form QFI (Eq. (1)) of a family of (possibly infinite-dimensional) states. -/
def bqfi {ι : Type} [DecidableEq ι] (Θ : Set ℝ) (ρ : ℝ → Matrix ι ι ℂ) (θ : ℝ) : ℝ≥0∞ :=
  qfiOf Θ θ (fun θ' => fidOp (ρ θ) (ρ θ'))

/-- An adaptive protocol with `n` probings of a bosonic box from `m` to `m'` modes. -/
structure BProtocol (m m' n : ℕ) where
  /-- Finite-dimensional part of the register at round `i`. -/
  k : ℕ → ℕ
  /-- Number of register modes at round `i`. -/
  M : ℕ → ℕ
  /-- Finite-dimensional part of the output. -/
  kOut : ℕ
  /-- Number of output modes. -/
  MOut : ℕ
  /-- Initial register state together with the first probe. -/
  ρ0 : Matrix (Reg (k 0) (M 0) × Fock m) (Reg (k 0) (M 0) × Fock m) ℂ
  /-- Kraus operators of the operation after the `(i+1)`-th probing. -/
  Λ : ∀ i, ℕ → Matrix (Reg (k (i + 1)) (M (i + 1)) × Fock m) (Reg (k i) (M i) × Fock m') ℂ
  /-- Kraus operators of the final operation. -/
  Λfin : ℕ → Matrix (Reg kOut MOut) (Reg (k n) (M n) × Fock m) ℂ

/-- Validity: `ρ0` is a density operator and the operations used are channels. -/
def BProtocol.IsValid {m m' n : ℕ} (P : BProtocol m m' n) : Prop :=
  IsDensityOp P.ρ0 ∧ (∀ i < n, IsKraus (P.Λ i)) ∧ IsKraus P.Λfin

/-- Register state (with the next probe) before the `(i+1)`-th probing, for the box `K`. -/
def BProtocol.stateAt {m m' n : ℕ} (P : BProtocol m m' n) (K : ℕ → Matrix (Fock m') (Fock m) ℂ) :
    (i : ℕ) → Matrix (Reg (P.k i) (P.M i) × Fock m) (Reg (P.k i) (P.M i) × Fock m) ℂ
  | 0 => P.ρ0
  | i + 1 => krausApply (P.Λ i) (krausApply (ampK K) (P.stateAt K i))

/-- Output state of the protocol for the box `K` (Eq. (25)). -/
def BProtocol.output {m m' n : ℕ} (P : BProtocol m m' n) (K : ℕ → Matrix (Fock m') (Fock m) ℂ) :
    Matrix (Reg P.kOut P.MOut) (Reg P.kOut P.MOut) ℂ :=
  krausApply P.Λfin (P.stateAt K n)

/-- Mean total photon number `Tr(N̂ ρ)` of all register and probe modes, in `[0, ∞]`. -/
def regEnergy {k M m : ℕ} (ρ : Matrix (Reg k M × Fock m) (Reg k M × Fock m) ℂ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal ((((∑ j, x.1.2 j) + ∑ j, x.2 j : ℕ) : ℝ) * (ρ x x).re)

/-- **Energy-bounded** protocol for a family of boxes: for every member `t` a finite `N(t)`
bounds the mean total photon number of the register state fed into every probing. -/
def BProtocol.EnergyBounded {m m' n : ℕ} {T : Type*} (P : BProtocol m m' n)
    (E : T → ℕ → Matrix (Fock m') (Fock m) ℂ) : Prop :=
  ∀ t, ∃ N : ℝ, ∀ i < n, regEnergy (P.stateAt (E t) i) ≤ ENNReal.ofReal N

/-- Mean total photon number `Tr(N̂ ρ)` of an `m`-mode operator, in `[0, ∞]`. -/
def fockEnergy {m : ℕ} (ρ : Matrix (Fock m) (Fock m) ℂ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (((∑ j, x j : ℕ) : ℝ) * (ρ x x).re)

/-- The channel with Kraus operators `K` maps density operators of finite mean photon number to
operators of finite mean photon number. -/
def PreservesFiniteEnergy {m m' : ℕ} (K : ℕ → Matrix (Fock m') (Fock m) ℂ) : Prop :=
  ∀ ρ, IsDensityOp ρ → fockEnergy ρ ≠ ⊤ → fockEnergy (krausApply K ρ) ≠ ⊤

/-- **Bosonic adaptive QFI**: supremum of the QFI of the output over valid energy-bounded
protocols. -/
def bAdaptiveQFI {m m' : ℕ} (Θ : Set ℝ) (E : ℝ → ℕ → Matrix (Fock m') (Fock m) ℂ) (n : ℕ)
    (θ : ℝ) : ℝ≥0∞ :=
  ⨆ (P : BProtocol m m' n) (_ : P.IsValid) (_ : P.EnergyBounded (fun t : Θ => E t)),
    bqfi Θ (fun θ' => P.output (E θ')) θ

/-- Error probability (Eq. (11)) of a bosonic discrimination protocol. -/
def bErrProb {m m' n : ℕ} (P : BProtocol m m' n) (E₀ E₁ : ℕ → Matrix (Fock m') (Fock m) ℂ) : ℝ :=
  (1 - traceDistOp (P.output E₀) (P.output E₁)) / 2

/-- **Bosonic adaptive discrimination error**: infimum of `bErrProb` over valid protocols that
are energy-bounded for both channels. -/
def bperr {m m' : ℕ} (E₀ E₁ : ℕ → Matrix (Fock m') (Fock m) ℂ) (n : ℕ) : ℝ :=
  ⨅ P : {P : BProtocol m m' n // P.IsValid ∧ P.EnergyBounded ![E₀, E₁]}, bErrProb P.1 E₀ E₁

/-- Characteristic function `χ_ρ(α) = Tr(ρ D(α))` of an `m`-mode operator. -/
def charFun {m : ℕ} (ρ : Matrix (Fock m) (Fock m) ℂ) (α : Fin m → ℂ) : ℂ :=
  opTrace (opMul ρ (disp α))

end TeleMetrology


