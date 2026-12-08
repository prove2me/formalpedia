-- Prove2me | Definitions.hex_98.hex_ba.Def_TeleMetrology_Finite
-- name    : TeleMetrology_Finite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:02.235724+00:00
-- url     : https://prove2.me/theorems/98bac7e0-e631-5110-9926-1e528178e916
-- title:
--   Finite-dimensional channels, Weyl operators, (joint) teleportation covariance, Choi matrix, adaptive protocols, QFI and adaptive QFI, regularity (R), $p_{err}$, diamond distance, programmable channels
-- statement:
--   Systems are $\mathbb C^\kappa$ for finite types $\kappa$; a map $\mathcal E:\mathbb C^\kappa\to\mathbb C^\iota$ sends $\kappa\times\kappa$ matrices to $\iota\times\iota$ matrices.
--
--   * A **density matrix** is positive semidefinite with trace one; a **channel** (CPTP) is linear, trace preserving and completely positive ($\mathrm{id}_{\mathbb C^r}\otimes\mathcal E$ preserves positivity for every $r$; $\otimes$ of maps is the published QFairEx.kronMap). $\mathcal E^{\otimes n}$ is the linear extension of $\otimes_iA_i\mapsto\otimes_i\mathcal E(A_i)$.
--   * **Weyl operators** $W_{a,b}=X^aZ^b$ on $\mathbb C^d$, $X|j\rangle=|j+1\bmod d\rangle$, $Z|j\rangle=e^{2\pi ij/d}|j\rangle$: the teleportation unitaries at finite dimension.
--   * A family $(\mathcal E_t)_{t\in T}$ of channels $\mathbb C^d\to\mathbb C^{d'}$ is **jointly teleportation-covariant** if for every $W_{a,b}$ there is one unitary $V$ on $\mathbb C^{d'}$ with $\mathcal E_t(W\rho W^\dagger)=V\mathcal E_t(\rho)V^\dagger$ for all $t$ and $\rho$; a single channel is **teleportation-covariant** (Eq. (2)) if the one-member family is.
--   * **Choi matrix** $\rho_{\mathcal E}=(\mathrm{id}\otimes\mathcal E)(\Phi)$, $|\Phi\rangle=d^{-1/2}\sum_j|jj\rangle$ (reference first, Eq. (65)). **Root fidelity** = published WildeQIT.rootFidelity; **trace distance** $D=\tfrac12\|\cdot\|_1$ (from WildeQIT.traceDist).
--   * An **adaptive protocol** with $n$ probings of a box $\mathbb C^d\to\mathbb C^{d'}$ (Fig. 1): finite register systems $R_i$ (one per round, arbitrary), an initial state $\rho_0$ of $R_0$ and the first probe, maps $\Lambda_i:R_i\otimes\mathbb C^{d'}\to R_{i+1}\otimes\mathbb C^d$ after the $(i+1)$-th probing, and a final map $\Lambda_{\mathrm{fin}}:R_n\otimes\mathbb C^d\to\mathrm{Out}$. It is **valid** if $\rho_0$ is a state and $\Lambda_0,\dots,\Lambda_{n-1},\Lambda_{\mathrm{fin}}$ are CPTP. Its **output** for the box $\mathcal E$ is $\rho^n_{ab}=\Lambda_{\mathrm{fin}}\Lambda_{n-1}(\mathrm{id}\otimes\mathcal E)\cdots\Lambda_0(\mathrm{id}\otimes\mathcal E)(\rho_0)$ (Eq. (25)).
--   * $\mathrm{qfi}(\Theta,\rho,\theta)$ is the fidelity-form QFI of a family of states; the **adaptive QFI** is $\bar I^n_\theta=\sup_P\mathrm{qfi}$ of the output over all valid protocols; the **Choi QFI** is $B(\rho_{\mathcal E_\theta})=\mathrm{qfi}$ of $\theta\mapsto\rho_{\mathcal E_\theta}$ (Eq. (7)).
--   * **Regularity (R)** at $\theta$: on an open interval around $\theta$ contained in $\Theta$ the entries of $\rho_{\mathcal E_t}$ are $C^2$ in $t$ and its rank is constant.
--   * Discrimination: $p(k'\neq k|P)=[1-D(\rho^n_{ab}(0),\rho^n_{ab}(1))]/2$ (Eq. (11)); $p_{err}=\inf_P p(k'\neq k|P)$ over valid protocols.
--   * **Diamond distance** $\|\Phi-\Psi\|_\diamond=\sup\|(\Phi\otimes I_B)(\rho_{AB})-(\Psi\otimes I_B)(\rho_{AB})\|_1\in[0,\infty]$ over finite ancillas $B=\mathbb C^r$ and density matrices $\rho_{AB}$ (Eq. (86), unhalved).
--   * **Programmable channel** $\mathcal E(\rho)=\mathcal U(\rho\otimes\sigma)$ (Eq. (4)).
--
--   **Formalization Note** The paper's last operation $\Lambda_n$ is $\Lambda_{\mathrm{fin}}\circ\Lambda_{n-1}$; splitting it lets the output system be arbitrary and gives the right protocol at $n=0$. All operations are arbitrary CPTP maps, as in the paper ("$\bar\Lambda$ may be an arbitrary CPTP map"), measurements being deferred and outputs averaged (footnote 49). $p_{err}$ is an infimum over the subtype of valid protocols (nonempty for $d\ge1$, values in $[0,1/2]$). The joint covariance notion is the declared correction used by the theorems; `IsTeleCovariant` is the paper's Eq. (2).
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, pp. 1-3 (Fig. 1, Eqs. (1)-(4), (11)); Eqs. (19), (25), (65), (86), pp. 7, 8, 12, 15

import Mathlib
import Definitions.hex_5a.hex_1e.Def_TeleMetrology_Basic
import Definitions.hex_5a.hex_2f.Def_TeleMetrology_Operators
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_25.hex_d4.Def_WildeQIT_traceDist
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap

open Filter Topology MeasureTheory
open scoped ENNReal ComplexOrder MatrixOrder

/-!
# Finite-dimensional channels, teleportation covariance, adaptive protocols, QFI and `p_err`

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3:
adaptive protocols (pp. 1–2, Fig. 1, footnote 49; Eq. (25), p. 8), QFI and adaptive QFI (Eq. (1),
p. 2), teleportation covariance (Eq. (2), p. 2), Choi matrix (Eq. (3), p. 2; Eq. (65), p. 12),
programmable channels (Eq. (4), p. 2; Eq. (19), p. 7), discrimination (Eq. (11), p. 3), diamond
norm (Eq. (86), p. 15).

Systems are `ℂ^κ` for finite types `κ`; operators are `Matrix κ κ ℂ`; a map `Chan κ ι` sends
operators on `ℂ^κ` to operators on `ℂ^ι`.

* `IsDensity ρ`: `ρ ≥ 0`, `Tr ρ = 1`. `IsCPTP Φ`: linear, trace preserving, completely positive
  (`id_{ℂ^r} ⊗ Φ` preserves positivity for every `r`). `Φ ⊗ Ψ` is the published `QFairEx.kronMap`.
* `chanPow Φ n = Φ^{⊗n}`; `tensorPow ρ n = ρ^{⊗n}` (from `Operators`).
* `weyl d a b = X^a Z^b`, `X|j⟩ = |j + 1 mod d⟩`, `Z|j⟩ = e^{2πij/d}|j⟩`: the teleportation
  unitaries (generalized Pauli operators) at finite dimension.
* `IsJointlyTeleCovariant E` for a family `E : T → Chan (Fin d) (Fin d')`: for every
  teleportation unitary `U = X^a Z^b` there is one unitary `V` on `ℂ^{d'}` with
  `E_t(U ρ U†) = V E_t(ρ) V†` for all `t` and `ρ` (Eq. (2) with a `t`-independent `V`).
  `IsTeleCovariant E` is the single-channel notion (Eq. (2)).
* `choi E = (id ⊗ E)(Φ)`, `|Φ⟩ = d^{-1/2} ∑_j |jj⟩` (reference first; Eq. (65)).
* `rootFidelity` is the published `WildeQIT.rootFidelity` (`‖√ρ√σ‖₁`, the Bures fidelity of
  footnote 50); `traceDistance ρ σ = ½‖ρ − σ‖₁` (Eq. (43)) from the published
  `WildeQIT.traceDist`.
* `Protocol d d' n`: an adaptive protocol with `n` probings of a box `ℂ^d → ℂ^{d'}` (Fig. 1).
  Registers are arbitrary finite systems `R i` that may change from round to round. `ρ0` is the
  initial state of `R 0` together with the first probe; `Λ i : R i ⊗ ℂ^{d'} → R (i+1) ⊗ ℂ^d`
  is the joint quantum operation after the `(i+1)`-th probing (it stores the output `b_{i+1}` and
  emits the next probe); `Λfin : R n ⊗ ℂ^d → Out` is the final operation (the paper's `Λ_n` is
  `Λfin ∘ Λ (n−1)`). Measurements are deferred and the output is averaged over outcomes
  (footnote 49), so all maps are CPTP and arbitrary (not only LOCC; p. 2: "`Λ̄` may be an
  arbitrary CPTP map"). `output P E = Λfin (Λ (n−1) (… Λ 0 ((id ⊗ E)(ρ0)) …))` (Eq. (25)).
* `qfi Θ ρ θ` is the fidelity-form QFI (Eq. (1)) of a family of states; `adaptiveQFI` is its
  supremum over all valid protocols (`Ī^n_θ = sup_P I^n_θ(P)`); `choiQFI Θ E θ = B(ρ_{E_θ})`.
* `ChoiRegular Θ E θ` (regularity premise (R)): on an open interval around `θ` inside `Θ` the
  entries of the Choi matrix are `C²` in the parameter and its rank is constant.
* `errProb P E₀ E₁ = [1 − D(ρ^n_ab(0), ρ^n_ab(1))]/2` (Eq. (11)) and
  `perr E₀ E₁ n = inf_P errProb` over all valid protocols.
* `diamondDist Φ Ψ = sup_{r, ρ_AB} ‖(Φ ⊗ I_B)(ρ_AB) − (Ψ ⊗ I_B)(ρ_AB)‖₁` (Eq. (86)), over
  every finite ancilla `B = ℂ^r` and density matrix `ρ_AB`, in `[0, ∞]`.
* `progChan U σ = U(· ⊗ σ)`: the programmable channel with processor `U` and programme state
  `σ` (Eq. (4)).
-/

noncomputable section

namespace TeleMetrology

open Matrix

/-- Maps from operators on `ℂ^κ` to operators on `ℂ^ι`. -/
abbrev Chan (κ ι : Type) := Matrix κ κ ℂ → Matrix ι ι ℂ

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity {κ : Type} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A quantum channel (CPTP map): linear, trace preserving and completely positive. -/
def IsCPTP {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] (Φ : Chan κ ι) : Prop :=
  (∀ X Y, Φ (X + Y) = Φ X + Φ Y) ∧ (∀ (c : ℂ) X, Φ (c • X) = c • Φ X) ∧
  (∀ X, (Φ X).trace = X.trace) ∧
  ∀ (r : ℕ) (X : Matrix (Fin r × κ) (Fin r × κ) ℂ), X.PosSemidef →
    (QFairEx.kronMap (id : Chan (Fin r) (Fin r)) Φ X).PosSemidef

/-- `Φ^{⊗n}`, the linear extension of `⊗_i A_i ↦ ⊗_i Φ(A_i)` (through matrix units). -/
def chanPow {κ ι : Type} [Fintype κ] [DecidableEq κ] (Φ : Chan κ ι) (n : ℕ) :
    Chan (Fin n → κ) (Fin n → ι) :=
  fun X a b => ∑ x, ∑ y, X x y * ∏ i, Φ (Matrix.single (x i) (y i) 1) (a i) (b i)

/-- Weyl (generalized Pauli) operator `X^a Z^b` on `ℂ^d`:
`(X^a Z^b)_{ij} = e^{2πi b j/d}` if `i ≡ j + a (mod d)`, else `0`. -/
def weyl (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + (a : ℕ)) % d then
    Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) * (j : ℕ) : ℕ) / d) else 0

/-- **Joint teleportation covariance** of a family of channels: for every teleportation unitary
`U = X^a Z^b` one unitary `V` works for every member: `E_t(U ρ U†) = V E_t(ρ) V†`. -/
def IsJointlyTeleCovariant {d d' : ℕ} {T : Type*} (E : T → Chan (Fin d) (Fin d')) : Prop :=
  ∀ a b : Fin d, ∃ V ∈ Matrix.unitaryGroup (Fin d') ℂ, ∀ t ρ,
    E t (weyl d a b * ρ * (weyl d a b)ᴴ) = V * E t ρ * Vᴴ

/-- **Teleportation covariance** of one channel (Eq. (2)). -/
def IsTeleCovariant {d d' : ℕ} (E : Chan (Fin d) (Fin d')) : Prop :=
  IsJointlyTeleCovariant (fun _ : Unit => E)

/-- The maximally entangled state `Φ = |Φ⟩⟨Φ|`, `|Φ⟩ = d^{-1/2} ∑_j |jj⟩` (Eq. (65)). -/
def maxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / (d : ℂ) else 0

/-- **Choi matrix** `ρ_E = (id ⊗ E)(Φ)` (reference first). -/
def choi {d d' : ℕ} (E : Chan (Fin d) (Fin d')) : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ :=
  QFairEx.kronMap (id : Chan (Fin d) (Fin d)) E (maxEnt d)

/-- Bures (root) fidelity `F(ρ, σ) = ‖√ρ√σ‖₁ = Tr √(√σ ρ √σ)` (footnote 50). -/
abbrev rootFidelity {κ : Type} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) : ℝ :=
  WildeQIT.rootFidelity ρ σ

/-- Trace distance `D(ρ, σ) = ½‖ρ − σ‖₁` (Eq. (43)). -/
def traceDistance {κ : Type} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) : ℝ :=
  WildeQIT.traceDist ρ σ / 2

/-- An **adaptive protocol** with `n` probings of a box `ℂ^d → ℂ^{d'}` (Fig. 1, Eq. (25)):
registers `R i`, initial state `ρ0` on `R 0 ⊗ ℂ^d`, interleaved operations
`Λ i : R i ⊗ ℂ^{d'} → R (i+1) ⊗ ℂ^d`, final operation `Λfin : R n ⊗ ℂ^d → Out`. -/
structure Protocol (d d' n : ℕ) where
  /-- The register (all of Alice's and Bob's systems except the probe in transit) at round `i`. -/
  R : ℕ → Type
  [finR : ∀ i, Fintype (R i)]
  [decR : ∀ i, DecidableEq (R i)]
  /-- The final output system. -/
  Out : Type
  [finOut : Fintype Out]
  [decOut : DecidableEq Out]
  /-- Initial register state together with the first probe `a₁`. -/
  ρ0 : Matrix (R 0 × Fin d) (R 0 × Fin d) ℂ
  /-- Operation after the `(i+1)`-th probing. -/
  Λ : ∀ i, Chan (R i × Fin d') (R (i + 1) × Fin d)
  /-- Final operation. -/
  Λfin : Chan (R n × Fin d) Out

attribute [instance] Protocol.finR Protocol.decR Protocol.finOut Protocol.decOut

/-- Validity: `ρ0` is a state and all operations used are CPTP. -/
def Protocol.IsValid {d d' n : ℕ} (P : Protocol d d' n) : Prop :=
  IsDensity P.ρ0 ∧ (∀ i < n, IsCPTP (P.Λ i)) ∧ IsCPTP P.Λfin

/-- Register state (with the next probe) before the `(k+1)`-th probing, for the box `E`. -/
def Protocol.stateAt {d d' n : ℕ} (P : Protocol d d' n) (E : Chan (Fin d) (Fin d')) :
    (k : ℕ) → Matrix (P.R k × Fin d) (P.R k × Fin d) ℂ
  | 0 => P.ρ0
  | k + 1 => P.Λ k (QFairEx.kronMap (id : Chan (P.R k) (P.R k)) E (P.stateAt E k))

/-- Output state `ρ^n_ab` of the protocol for the box `E` (Eq. (25)). -/
def Protocol.output {d d' n : ℕ} (P : Protocol d d' n) (E : Chan (Fin d) (Fin d')) :
    Matrix P.Out P.Out ℂ :=
  P.Λfin (P.stateAt E n)

/-- Fidelity-form QFI (Eq. (1)) of a family of states `ρ`, parameter set `Θ`, at `θ`. -/
def qfi {κ : Type} [Fintype κ] [DecidableEq κ] (Θ : Set ℝ) (ρ : ℝ → Matrix κ κ ℂ) (θ : ℝ) :
    ℝ≥0∞ :=
  qfiOf Θ θ (fun θ' => rootFidelity (ρ θ) (ρ θ'))

/-- **Adaptive QFI** `Ī^n_θ = sup_P I^n_θ(P)` over all valid adaptive protocols. -/
def adaptiveQFI {d d' : ℕ} (Θ : Set ℝ) (E : ℝ → Chan (Fin d) (Fin d')) (n : ℕ) (θ : ℝ) :
    ℝ≥0∞ :=
  ⨆ (P : Protocol d d' n) (_ : P.IsValid), qfi Θ (fun θ' => P.output (E θ')) θ

/-- **Choi QFI** `B(ρ_{E_θ}) = 8[1 − F(ρ_{E_θ}, ρ_{E_{θ+dθ}})]/dθ²` (Eq. (7)). -/
def choiQFI {d d' : ℕ} (Θ : Set ℝ) (E : ℝ → Chan (Fin d) (Fin d')) (θ : ℝ) : ℝ≥0∞ :=
  qfi Θ (fun θ' => choi (E θ')) θ

/-- Regularity premise (R): on an open interval around `θ` contained in `Θ`, the entries of the
Choi matrix are `C²` in the parameter and its rank is constant. -/
def ChoiRegular {d d' : ℕ} (Θ : Set ℝ) (E : ℝ → Chan (Fin d) (Fin d')) (θ : ℝ) : Prop :=
  ∃ ε > 0, Set.Ioo (θ - ε) (θ + ε) ⊆ Θ ∧
    (∀ i j, ContDiffOn ℝ 2 (fun t => choi (E t) i j) (Set.Ioo (θ - ε) (θ + ε))) ∧
    ∀ t ∈ Set.Ioo (θ - ε) (θ + ε), (choi (E t)).rank = (choi (E θ)).rank

/-- Error probability of a discrimination protocol (Eq. (11)), Helstrom-optimal final
measurement: `[1 − D(ρ^n_ab(0), ρ^n_ab(1))]/2`. -/
def errProb {d d' n : ℕ} (P : Protocol d d' n) (E₀ E₁ : Chan (Fin d) (Fin d')) : ℝ :=
  (1 - traceDistance (P.output E₀) (P.output E₁)) / 2

/-- **Adaptive discrimination error** `p_err = inf_P p(k' ≠ k | P)` over all valid protocols. -/
def perr {d d' : ℕ} (E₀ E₁ : Chan (Fin d) (Fin d')) (n : ℕ) : ℝ :=
  ⨅ P : {P : Protocol d d' n // P.IsValid}, errProb P.1 E₀ E₁

/-- **Diamond distance** `‖Φ − Ψ‖_⋄ = sup_{ρ_AB} ‖(Φ ⊗ I_B)(ρ_AB) − (Ψ ⊗ I_B)(ρ_AB)‖₁`
(Eq. (86)), over every finite ancilla `B = ℂ^r` and density matrix `ρ_AB`. Unhalved. -/
def diamondDist {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Φ Ψ : Chan κ ι) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (ρ : Matrix (κ × Fin r) (κ × Fin r) ℂ) (_ : IsDensity ρ),
    ENNReal.ofReal (WildeQIT.traceNorm
      (QFairEx.kronMap Φ (id : Chan (Fin r) (Fin r)) ρ -
        QFairEx.kronMap Ψ (id : Chan (Fin r) (Fin r)) ρ))

/-- **Programmable channel** `E(ρ) = U(ρ ⊗ σ)` with processor `U` and programme state `σ`
(Eq. (4)). -/
def progChan {κ π ι : Type} (U : Chan (κ × π) ι) (σ : Matrix π π ℂ) : Chan κ ι :=
  fun ρ => U (Matrix.kroneckerMap (· * ·) ρ σ)

end TeleMetrology


