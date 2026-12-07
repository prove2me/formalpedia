-- Prove2me | Definitions.hex_b2.hex_28.Def_AdessoEoF_Channels
-- name    : AdessoEoF_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:12.859009+00:00
-- url     : https://prove2.me/theorems/b228ea87-190c-52d6-a3c8-0202b9c85e56
-- title:
--   Phase-insensitive Gaussian channels, LOCC simulation codes and channel entanglement cost
-- statement:
--   1. For $\tau>0$, $y\ge0$, $\mathcal N_{\tau,y}$ is the single-mode channel with $\mathcal N^\dagger(D(\alpha))=e^{-y|\alpha|^2}D(\sqrt\tau\alpha)$ (covariance $\gamma\mapsto\tau\gamma+yI$): thermal loss $L_{\eta,N_B}$ ($\tau=\eta$, $y=(1-\eta)(N_B+\tfrac12)$), thermal amplifier $A_{G,N_B}$ ($\tau=G$, $y=(G-1)(N_B+\tfrac12)$), additive noise $T_\xi$ ($\tau=1$, $y=\xi$), identity ($\tau=1$, $y=0$). $\delta_{\mathcal N}$ is given by Eq. (S109).
--   2. $\sigma_{\mathcal N}(N_S)=(\mathrm{id}\otimes\mathcal N)(\psi_{N_S})$, $\psi_{N_S}$ the TMSV with $q=\sqrt{N_S/(N_S+1)}$ (Eq. (S107)).
--   3. A finite-round **LOCC protocol** between Alice's and Bob's workspaces: alternating instruments with outcomes in $\mathbb R$ (any standard Borel outcome space), each depending on all earlier outcomes.
--   4. The trace distance $\tfrac12\|\rho-\sigma\|_1=\sup_{0\le E\le I}\mathrm{Re}\,\mathrm{Tr}\,E(\rho-\sigma)$.
--   5. Following Wilde [23]: a **parallel** simulation of $\mathcal N^{\otimes n}$ consumes a maximally entangled state $\Phi_M$ and has error at most $\varepsilon$ in diamond distance; a **sequential** simulation is tested by adaptive sequential discriminators. $E_C^{(p)}(\mathcal N)$ and $E_C(\mathcal N)$ are the infima of the rates $r$ (nats per use) such that for all $\varepsilon,\delta>0$ and all large $n$ a code with $\ln M\le n(r+\delta)$ and error $\le\varepsilon$ exists.
--
--   **Formalization Note** Channels are defined through characteristic functions, which determine a trace-class operator. Workspaces are fixed separable spaces containing the channel registers, the resource halves and an ancilla $\ell^2(\mathbb N)$; the discriminator's memory is $\ell^2(\mathbb N)$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Sec. S7, Eqs. (S107)-(S109), p. 16; Ref. [23]

import Mathlib
import Definitions.hex_4b.hex_7a.Def_AdessoEoF_Gaussian

open scoped ENNReal ComplexConjugate ComplexOrder
open MeasureTheory

namespace AdessoEoF

/-!
# Phase-insensitive Gaussian channels and their entanglement cost

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
Sec. S7, p. 16, Eqs. (S107)–(S109); Ref. [23] (M. M. Wilde, *Entanglement cost and quantum
channel simulation*, Phys. Rev. A 98, 042338 (2018)).

**Channels.** For `τ > 0`, `y ≥ 0` the phase-insensitive Gaussian channel `𝒩_{τ,y}` on a mode is
characterized by `𝒩†(D(α)) = e^{−y|α|²} D(√τ α)`, i.e. on covariance matrices
`γ ↦ τγ + yI`. `gaussChan τ y ρ` applies `𝒩_{τ,y}` to every mode `j ∈ M` of the second factor of a
state on `R × Occ M` (the first factor `R` is untouched): it is the density matrix whose partial
characteristic function `χ(α⃗) = Tr₂[ρ (I ⊗ ⊗ⱼ D(αⱼ))]` is `χ_ρ(√τ α⃗) ∏ⱼ e^{−y|αⱼ|²}`. The
thermal-loss channel `L_{η,N_B}` (`b ↦ √η a + √(1−η) e`) is `τ = η`, `y = (1−η)(N_B + 1/2)`; the
thermal amplifier `A_{G,N_B}` (`b ↦ √G a + √(G−1) e†`) is `τ = G`, `y = (G−1)(N_B + 1/2)`; the
additive-noise channel `T_ξ` is `τ = 1`, `y = ξ`; the identity channel is `τ = 1`, `y = 0`
(`GChan`, with `GChan.valid` the parameter ranges `0 < η < 1`, `G > 1`, `N_B ≥ 0`, `ξ > 0`, and
`GChan.delta` the quantity `δ_N` of Eq. (S109)).

**Channel output on the TMSV.** `sigmaN τ y N_S = (id ⊗ 𝒩)(ψ_{N_S})`, `ψ_{N_S} = |Ψ_{q(N_S)}⟩⟨Ψ_{q(N_S)}|`,
`q(N_S) = √(N_S/(N_S+1))` (Eq. (S107)).

**LOCC.** An `r`-round LOCC protocol (`LOCCProtocol P Q`) on Alice's workspace `ℓ²(P)` and Bob's
workspace `ℓ²(Q)`: in round `j` (Alice for even `j`, Bob for odd `j`) the acting party applies an
instrument whose outcome `ω ∈ ℝ` (any standard Borel outcome space embeds in `ℝ`) is distributed
according to a measure `ν(h)` and whose operation for outcome `ω` has Kraus operators
`K(h, ω, l)`, `l ∈ ℕ`, all depending on the history `h` of earlier outcomes (classical
communication); `∑ₗ ∫ K†K dν = I`. `LOCCProtocol.apply` runs the protocol on a state of
`R × P × Q` (a reference `R` untouched).

**Trace distance.** `traceDist ρ σ = ½‖ρ − σ‖₁ = sup_{0 ≤ E ≤ I} Re Tr(E(ρ − σ))`.

**Simulation codes (Wilde [23]).** A resource `Φ_M` (maximally entangled, Schmidt rank `M`) is
shared; all other workspace registers start in `|0⟩`.
* Parallel (`IsParCode`): Alice holds the `n` channel inputs, Bob receives the `n` outputs; the
  code simulates `𝒩^{⊗n}` with error `ε` if for every input state `ω` on `Rₙ × Aⁿ` (reference
  `Rₙ ≅ Aⁿ`) the trace distance between `(id ⊗ 𝒩^{⊗n})(ω)` and the protocol's output is `≤ ε`
  (diamond-norm criterion).
* Sequential (`seqError`): `n` rounds; in round `k` the discriminator's current input mode is
  handed to Alice, the LOCC protocol `Πₖ` is run, Bob's output mode is handed back, and the
  discriminator applies an arbitrary channel to its memory `ℓ²(ℕ)` and the mode before the next
  round (an adaptive sequential test). The error is the supremum over all discriminators of the
  trace distance between the final states obtained with `𝒩` and with the simulation.
* `ECpar τ y`, `ECseq τ y`: the infimum of the rates `r` (nats per use) such that for all
  `ε, δ > 0` and all large `n` there is a code for `n` uses with `ln M ≤ n(r + δ)` and error
  `≤ ε`. Values in `[0, ∞]`.

**Formalization Note.** Channels on the modes are defined through characteristic functions,
which determine a trace-class operator; `gaussChan` is selected with `Classical.choose` (unique).
LOCC protocols have finitely many rounds, each with a general (continuous or discrete) instrument;
workspaces are fixed separable spaces `ℓ²(P)`, `ℓ²(Q)` containing the channel registers, the
resource halves and an ancilla `ℓ²(ℕ)`, which can host any separable memory.
-/

section chan

variable {R : Type*} {M : Type*} [Fintype M]

/-- The partial characteristic function `Tr₂[ρ (I ⊗ ⊗ⱼ D(αⱼ))]` of a state on `R × Occ M`. -/
noncomputable def partialChar (ρ : R × Occ M → R × Occ M → ℂ) (α : M → ℂ) : R → R → ℂ :=
  fun r r' => ∑' x : Occ M, ∑' y : Occ M, ρ (r, x) (r', y) * ∏ j, dispEntry (α j) (y j) (x j)

open Classical in
/-- `(id_R ⊗ 𝒩_{τ,y}^{⊗M})(ρ)`: the phase-insensitive Gaussian channel with `𝒩†(D(α)) =
e^{−y|α|²} D(√τ α)` on every mode of the second factor. -/
noncomputable def gaussChan (τ y : ℝ) (ρ : R × Occ M → R × Occ M → ℂ) :
    R × Occ M → R × Occ M → ℂ :=
  if h : ∃ σ : R × Occ M → R × Occ M → ℂ, IsDensity σ ∧
      ∀ α : M → ℂ, partialChar σ α =
        fun r r' => partialChar ρ (fun j => (Real.sqrt τ : ℂ) * α j) r r' *
          ∏ j, (Real.exp (-(y * ‖α j‖ ^ 2)) : ℂ)
  then h.choose else 0

end chan

/-- `σ_𝒩(N_S) = (id ⊗ 𝒩_{τ,y})(ψ_{N_S})` with `q(N_S) = √(N_S/(N_S+1))` (Eq. (S107)). -/
noncomputable def sigmaN (τ y NS : ℝ) : TwoModeIdx → TwoModeIdx → ℂ :=
  gaussChan (M := Unit) τ y (pureMat (tmsv (Real.sqrt (NS / (NS + 1)))))

/-- The channel families of Corollary S8. -/
inductive GChan
  /-- Thermal-loss channel `L_{η,N_B}`. -/
  | loss (η NB : ℝ)
  /-- Thermal amplifier `A_{G,N_B}`. -/
  | amp (G NB : ℝ)
  /-- Additive-noise channel `T_ξ`. -/
  | noise (ξ : ℝ)

/-- Parameter ranges: `0 < η < 1`, `G > 1`, `N_B ≥ 0`, `ξ > 0`. -/
def GChan.valid : GChan → Prop
  | .loss η NB => 0 < η ∧ η < 1 ∧ 0 ≤ NB
  | .amp G NB => 1 < G ∧ 0 ≤ NB
  | .noise ξ => 0 < ξ

/-- The gain `τ` (`η`, `G`, or `1`). -/
def GChan.tau : GChan → ℝ
  | .loss η _ => η
  | .amp G _ => G
  | .noise _ => 1

/-- The added noise `y` (`(1−η)(N_B+½)`, `(G−1)(N_B+½)`, or `ξ`). -/
noncomputable def GChan.yAdd : GChan → ℝ
  | .loss η NB => (1 - η) * (NB + 1 / 2)
  | .amp G NB => (G - 1) * (NB + 1 / 2)
  | .noise ξ => ξ

/-- `δ_𝒩` of Eq. (S109). -/
noncomputable def GChan.delta : GChan → ℝ
  | .loss η NB => |1 - Real.sqrt η| / (1 + Real.sqrt η) * (Real.sqrt (NB + 1) + Real.sqrt NB) ^ 2
  | .amp G NB => |1 - Real.sqrt G| / (1 + Real.sqrt G) * (Real.sqrt (NB + 1) + Real.sqrt NB) ^ 2
  | .noise ξ => ξ

section locc

variable {R P Q : Type*}

/-- `(I ⊗ K ⊗ I) σ (I ⊗ K ⊗ I)†` for an operator `K` on Alice's workspace. -/
noncomputable def conjA (K : P → P → ℂ) (σ : R × P × Q → R × P × Q → ℂ) :
    R × P × Q → R × P × Q → ℂ :=
  fun x y => ∑' p, ∑' p', K x.2.1 p * σ (x.1, p, x.2.2) (y.1, p', y.2.2) * conj (K y.2.1 p')

/-- `(I ⊗ I ⊗ K) σ (I ⊗ I ⊗ K)†` for an operator `K` on Bob's workspace. -/
noncomputable def conjB (K : Q → Q → ℂ) (σ : R × P × Q → R × P × Q → ℂ) :
    R × P × Q → R × P × Q → ℂ :=
  fun x y => ∑' q, ∑' q', K x.2.2 q * σ (x.1, x.2.1, q) (y.1, y.2.1, q') * conj (K y.2.2 q')

open Classical in
/-- An instrument density `(ν, K)` on `ℓ²(P)` is trace preserving: `∑ₗ ∫ K(ω,l)†K(ω,l) dν(ω) = I`,
with integrable, measurable entries. -/
def IsInstrument (ν : Measure ℝ) (K : ℝ → ℕ → P → P → ℂ) : Prop :=
  (∀ l x y, Measurable (fun ω => K ω l x y)) ∧
  (∀ l x y, Integrable (fun ω => ∑' z, conj (K ω l z x) * K ω l z y) ν) ∧
  ∀ x y, HasSum (fun l => ∫ ω, ∑' z, conj (K ω l z x) * K ω l z y ∂ν) (if x = y then 1 else 0)

/-- A finite-round LOCC protocol between Alice (workspace `ℓ²(P)`) and Bob (workspace `ℓ²(Q)`).
Round `j = h.length` (`h` the history of outcomes) is Alice's for even `j` and Bob's for odd `j`. -/
structure LOCCProtocol (P Q : Type) where
  /-- Number of rounds. -/
  r : ℕ
  /-- Outcome measure of the round, given the history. -/
  ν : List ℝ → Measure ℝ
  /-- Kraus densities of Alice's instruments. -/
  KA : List ℝ → ℝ → ℕ → P → P → ℂ
  /-- Kraus densities of Bob's instruments. -/
  KB : List ℝ → ℝ → ℕ → Q → Q → ℂ
  /-- Alice's instruments are trace preserving. -/
  instA : ∀ h : List ℝ, h.length < r → Even h.length → IsInstrument (ν h) (KA h)
  /-- Bob's instruments are trace preserving. -/
  instB : ∀ h : List ℝ, h.length < r → ¬ Even h.length → IsInstrument (ν h) (KB h)

/-- Run the remaining `k` rounds of an LOCC protocol after the history `h`. -/
noncomputable def LOCCProtocol.run {P Q : Type} (Pr : LOCCProtocol P Q) :
    ℕ → List ℝ → (R × P × Q → R × P × Q → ℂ) → (R × P × Q → R × P × Q → ℂ)
  | 0, _, σ => σ
  | k + 1, h, σ => fun x y => ∑' l, ∫ ω,
      Pr.run k (h ++ [ω])
        (if Even h.length then conjA (Pr.KA h ω l) σ else conjB (Pr.KB h ω l) σ) x y ∂(Pr.ν h)

/-- The LOCC channel of a protocol, applied to a state on `R × P × Q`. -/
noncomputable def LOCCProtocol.apply {P Q : Type} (Pr : LOCCProtocol P Q)
    (σ : R × P × Q → R × P × Q → ℂ) : R × P × Q → R × P × Q → ℂ :=
  Pr.run Pr.r [] σ

end locc

open Classical in
/-- `E` is an effect: `0 ≤ E ≤ I` (all finite sections). -/
def IsEffect {ι : Type*} (E : ι → ι → ℂ) : Prop :=
  (∀ s : Finset ι, (Matrix.of fun i j : s => E i j).PosSemidef) ∧
    ∀ s : Finset ι, (Matrix.of fun i j : s => (if i = j then 1 else 0) - E i j).PosSemidef

/-- The trace distance `½‖ρ − σ‖₁ = sup_{0 ≤ E ≤ I} Re Tr(E(ρ − σ))`, in `[0, ∞]`. -/
noncomputable def traceDist {ι : Type*} (ρ σ : ι → ι → ℂ) : ℝ≥0∞ :=
  ⨆ (E : ι → ι → ℂ) (_ : IsEffect E),
    ENNReal.ofReal (∑' x, ∑' y, E x y * (ρ y x - σ y x)).re

open Classical in
/-- The maximally entangled state `Φ_M` on `Fin M × Fin M` (Alice's index first). -/
noncomputable def maxEntM (M : ℕ) (i i' j j' : Fin M) : ℂ :=
  if i = i' ∧ j = j' then (1 / (M : ℂ)) else 0

/-- Alice's (and Bob's) workspace for a parallel simulation of `n` uses with a resource of
Schmidt rank `M`: the `n` channel registers, a resource half, an ancilla. -/
abbrev ParWork (n M : ℕ) := Occ (Fin n) × Fin M × ℕ

open Classical in
/-- Initial global state of a parallel simulation: the input `ω` on `Rₙ × Aⁿ` (Alice's registers),
`Φ_M` on the resource halves, ancillas and Bob's output registers in `|0⟩`. -/
noncomputable def initPar (n M : ℕ) (ω : Occ (Fin n) × Occ (Fin n) → Occ (Fin n) × Occ (Fin n) → ℂ) :
    Occ (Fin n) × ParWork n M × ParWork n M → Occ (Fin n) × ParWork n M × ParWork n M → ℂ :=
  fun x y =>
    if x.2.1.2.2 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.2 = 0 ∧ y.2.1.2.2 = 0 ∧ y.2.2.1 = 0 ∧ y.2.2.2.2 = 0
    then ω (x.1, x.2.1.1) (y.1, y.2.1.1) * maxEntM M x.2.1.2.1 x.2.2.2.1 y.2.1.2.1 y.2.2.2.1
    else 0

/-- The output of a parallel simulation: the reference and Bob's `n` output registers. -/
noncomputable def outPar (n M : ℕ)
    (σ : Occ (Fin n) × ParWork n M × ParWork n M → Occ (Fin n) × ParWork n M × ParWork n M → ℂ) :
    Occ (Fin n) × Occ (Fin n) → Occ (Fin n) × Occ (Fin n) → ℂ :=
  fun x y => ∑' a : ParWork n M, ∑' im : Fin M × ℕ,
    σ (x.1, a, (x.2, im.1, im.2)) (y.1, a, (y.2, im.1, im.2))

/-- `Π` is a parallel simulation of `𝒩_{τ,y}^{⊗n}` with resource `Φ_M` and error `ε`. -/
def IsParCode (τ y : ℝ) (n M : ℕ) (ε : ℝ) (Pr : LOCCProtocol (ParWork n M) (ParWork n M)) : Prop :=
  0 < M ∧ ∀ ω : Occ (Fin n) × Occ (Fin n) → Occ (Fin n) × Occ (Fin n) → ℂ, IsDensity ω →
    traceDist (gaussChan τ y ω) (outPar n M (Pr.apply (initPar n M ω))) ≤ ENNReal.ofReal ε

/-- The parallel entanglement cost `E_C^{(p)}(𝒩_{τ,y})` in nats per use (Wilde [23]). -/
noncomputable def ECpar (τ y : ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : ∀ ε > 0, ∀ δ > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ (M : ℕ)
      (Pr : LOCCProtocol (ParWork n M) (ParWork n M)),
      Real.log M ≤ n * (r + δ) ∧ IsParCode τ y n M ε Pr),
    ENNReal.ofReal r

/-- Workspace of each party in a sequential simulation: one channel register, a resource half
and a memory. -/
abbrev SeqWork (M : ℕ) := Occ Unit × Fin M × ℕ

/-- The discriminator's memory and the current mode (wire). -/
abbrev DiscIdx := ℕ × Occ Unit

/-- Apply a Kraus family on the first factor `R` of a state on `R × S`. -/
noncomputable def krausOnFst {R S : Type*} (C : ℕ → R → R → ℂ) (ρ : R × S → R × S → ℂ) :
    R × S → R × S → ℂ :=
  fun x y => ∑' l, ∑' r₁, ∑' r₂, C l x.1 r₁ * ρ (r₁, x.2) (r₂, y.2) * conj (C l y.1 r₂)

open Classical in
/-- A Kraus family on `ℓ²(ι)` is trace preserving: `∑ₗ Kₗ†Kₗ = I`. -/
def IsTPKraus {ι : Type*} (C : ℕ → ι → ι → ℂ) : Prop :=
  ∀ x y, HasSum (fun p : ℕ × ι => conj (C p.1 p.2 x) * C p.1 p.2 y) (if x = y then 1 else 0)

/-- The real run: the discriminator's state after `k` uses of `𝒩_{τ,y}` interleaved with its
channels `C₁, …` (no discriminator channel after the last use). -/
noncomputable def seqReal (τ y : ℝ) (C : ℕ → ℕ → DiscIdx → DiscIdx → ℂ) (ρ₀ : DiscIdx → DiscIdx → ℂ) :
    ℕ → DiscIdx → DiscIdx → ℂ
  | 0 => ρ₀
  | k + 1 => gaussChan (R := ℕ) (M := Unit) τ y
      (if k = 0 then ρ₀ else
        (fun x y' => ∑' l, ∑' z₁, ∑' z₂, C k l x z₁ * seqReal τ y C ρ₀ k z₁ z₂ * conj (C k l y' z₂)))

open Classical in
/-- Initial global state of a sequential simulation: the discriminator's state `ρ₀` on its memory
and the wire, `Φ_M` on the resource halves, all other registers in `|0⟩`. -/
noncomputable def initSeq (M : ℕ) (ρ₀ : DiscIdx → DiscIdx → ℂ) :
    DiscIdx × SeqWork M × SeqWork M → DiscIdx × SeqWork M × SeqWork M → ℂ :=
  fun x y =>
    if x.2.1.1 = 0 ∧ x.2.1.2.2 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.2 = 0 ∧
        y.2.1.1 = 0 ∧ y.2.1.2.2 = 0 ∧ y.2.2.1 = 0 ∧ y.2.2.2.2 = 0
    then ρ₀ x.1 y.1 * maxEntM M x.2.1.2.1 x.2.2.2.1 y.2.1.2.1 y.2.2.2.1
    else 0

/-- One simulated round: Alice discards her old input register and receives the wire, the LOCC
protocol runs, and Bob's output register is handed back as the new wire (his register is left in
`|0⟩`). -/
noncomputable def simRound {M : ℕ} (Pr : LOCCProtocol (SeqWork M) (SeqWork M))
    (τ₀ : DiscIdx × SeqWork M × SeqWork M → DiscIdx × SeqWork M × SeqWork M → ℂ) :
    DiscIdx × SeqWork M × SeqWork M → DiscIdx × SeqWork M × SeqWork M → ℂ :=
  let loaded : ℕ × SeqWork M × SeqWork M → ℕ × SeqWork M × SeqWork M → ℂ :=
    fun x y => ∑' z : Occ Unit,
      τ₀ ((x.1, x.2.1.1), (z, x.2.1.2), x.2.2) ((y.1, y.2.1.1), (z, y.2.1.2), y.2.2)
  let ran := Pr.apply loaded
  fun x y =>
    if x.2.2.1 = 0 ∧ y.2.2.1 = 0 then
      ran (x.1.1, x.2.1, (x.1.2, x.2.2.2)) (y.1.1, y.2.1, (y.1.2, y.2.2.2))
    else 0

/-- The simulated run after `k` rounds (protocols `Πₖ`, discriminator channels `Cₖ` between
rounds). -/
noncomputable def seqSim {M : ℕ} (Pr : ℕ → LOCCProtocol (SeqWork M) (SeqWork M))
    (C : ℕ → ℕ → DiscIdx → DiscIdx → ℂ) (ρ₀ : DiscIdx → DiscIdx → ℂ) :
    ℕ → DiscIdx × SeqWork M × SeqWork M → DiscIdx × SeqWork M × SeqWork M → ℂ
  | 0 => initSeq M ρ₀
  | k + 1 => simRound (Pr k)
      (if k = 0 then initSeq M ρ₀ else
        (fun x y => ∑' l, ∑' z₁, ∑' z₂,
          C k l x.1 z₁ * seqSim Pr C ρ₀ k (z₁, x.2) (z₂, y.2) * conj (C k l y.1 z₂)))

/-- The discriminator's final state in a simulated run (the simulator's workspaces traced out). -/
noncomputable def seqSimOut {M : ℕ} (Pr : ℕ → LOCCProtocol (SeqWork M) (SeqWork M))
    (C : ℕ → ℕ → DiscIdx → DiscIdx → ℂ) (ρ₀ : DiscIdx → DiscIdx → ℂ) (n : ℕ) :
    DiscIdx → DiscIdx → ℂ :=
  fun x y => ∑' ab : SeqWork M × SeqWork M, seqSim Pr C ρ₀ n (x, ab) (y, ab)

/-- The error of a sequential simulation of `n` uses of `𝒩_{τ,y}` against all adaptive
sequential discriminators. -/
noncomputable def seqError (τ y : ℝ) (n M : ℕ) (Pr : ℕ → LOCCProtocol (SeqWork M) (SeqWork M)) :
    ℝ≥0∞ :=
  ⨆ (ρ₀ : DiscIdx → DiscIdx → ℂ) (C : ℕ → ℕ → DiscIdx → DiscIdx → ℂ)
    (_ : IsDensity ρ₀ ∧ ∀ k, IsTPKraus (C k)),
    traceDist (seqReal τ y C ρ₀ n) (seqSimOut Pr C ρ₀ n)

/-- The (sequential) entanglement cost `E_C(𝒩_{τ,y})` in nats per use (Wilde [23]). -/
noncomputable def ECseq (τ y : ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : ∀ ε > 0, ∀ δ > 0, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ (M : ℕ)
      (Pr : ℕ → LOCCProtocol (SeqWork M) (SeqWork M)),
      0 < M ∧ Real.log M ≤ n * (r + δ) ∧ seqError τ y n M Pr ≤ ENNReal.ofReal ε),
    ENNReal.ofReal r

end AdessoEoF


