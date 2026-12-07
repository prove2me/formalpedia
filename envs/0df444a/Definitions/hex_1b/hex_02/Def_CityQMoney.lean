-- Prove2me | Definitions.hex_1b.hex_02.Def_CityQMoney
-- name    : CityQMoney
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:06:50.748495+00:00
-- url     : https://prove2.me/theorems/1b02a506-638f-5eb5-ac5f-6f3053c9e91b
-- title:
--   Quantum money: Wiesner's scheme, cloning channels, state designs and money from pseudorandom states
-- statement:
--   All registers are finite-dimensional. $t$ copies of a state on $\mathbb{C}^d$ live on $(\mathbb{C}^d)^{\otimes t}$.
--
--   **Channel.** A channel $\Phi$ from $\mathsf{In}$ to $\mathsf{Out}$ is a finite environment register $Z$ and a matrix $V : \mathbb{C}^{\mathsf{In}} \to \mathbb{C}^{\mathsf{Out}} \otimes \mathbb{C}^{Z}$; it is *valid* if $V^\dagger V = 1$. It acts as $\Phi(\rho) = \operatorname{tr}_Z(V \rho V^\dagger)$. For vectors $\psi$ on $\mathsf{In}$ and $\tau$ on $\mathsf{Out}$,
--
--   $$
--   \operatorname{succ}(\Phi, \psi, \tau) := \sum_{z \in Z} \Bigl| \sum_{o} \overline{\tau_o}\, (V\psi)_{(o,z)} \Bigr|^2 = \langle \tau | \Phi(|\psi\rangle\langle\psi|) | \tau \rangle .
--   $$
--
--   **Wiesner money.** For $\theta, x \in \{0,1\}^n$ the banknote is $|\psi_{\theta,x}\rangle := \bigotimes_{i=1}^n H^{\theta_i} |x_i\rangle$. For a channel $\Phi$ from $n$ qubits to $n + n$ qubits,
--
--   $$
--   \operatorname{wiesnerAdv}(\Phi) := \frac{1}{4^n} \sum_{\theta, x \in \{0,1\}^n} \operatorname{succ}\bigl(\Phi,\ \psi_{\theta,x},\ \psi_{\theta,x} \otimes \psi_{\theta,x}\bigr).
--   $$
--
--   **Ensembles and designs.** An ensemble $S$ on $\mathbb{C}^d$ is a finite index set $I$, weights $p_i \in \mathbb{R}$ and vectors $\psi_i \in \mathbb{C}^d$; it is *valid* if $p_i \ge 0$, $\sum_i p_i = 1$ and every $\psi_i$ is a unit vector. It is an *$n$-design* if
--
--   $$
--   \sum_{i \in I} p_i\, |\psi_i\rangle\langle\psi_i|^{\otimes n} = \frac{\Pi_{\mathrm{sym}}^{(n)}}{\binom{d+n-1}{n}},
--   $$
--
--   where $\Pi_{\mathrm{sym}}^{(n)} = \frac{1}{n!}\sum_{\sigma \in S_n} P_\sigma$ is the projector onto the symmetric subspace of $(\mathbb{C}^d)^{\otimes n}$. The right-hand side is $\mathbb{E}_{\psi \sim \mathrm{Haar}} |\psi\rangle\langle\psi|^{\otimes n}$; the model takes it as the definition of the Haar moment (`CityPRS.haar n d`). For a channel $\Phi$ from $t$ copies to $t+1$ copies,
--
--   $$
--   \operatorname{cloneFid}(S, \Phi) := \sum_{i} p_i \operatorname{succ}\bigl(\Phi,\ \psi_i^{\otimes t},\ \psi_i^{\otimes (t+1)}\bigr).
--   $$
--
--   **Money from a state generator.** A state generator $G$ maps a key $k \in K$ to a vector $\varphi_k \in \mathbb{C}^d$ (valid: all unit vectors). The banknote for $k$ is $\varphi_k$; verification of $t+1$ registers projects onto $\varphi_k^{\otimes(t+1)}$. For a channel $\Phi$ from $t$ copies to $t+1$ copies,
--
--   $$
--   \operatorname{moneyAdv}(G, \Phi) := \frac{1}{|K|} \sum_{k \in K} \operatorname{succ}\bigl(\Phi,\ \varphi_k^{\otimes t},\ \varphi_k^{\otimes (t+1)}\bigr).
--   $$
--
--   **PRS advantage** (from `Def_CityPRS.lean`). For an operator $E$ on $(\mathbb{C}^d)^{\otimes m}$,
--
--   $$
--   \operatorname{prsAdv}(G, m, E) := \Bigl|\, \frac{1}{|K|}\sum_{k} \langle \varphi_k^{\otimes m} | E | \varphi_k^{\otimes m} \rangle - \operatorname{tr}\Bigl(E \cdot \tfrac{\Pi_{\mathrm{sym}}^{(m)}}{\binom{d+m-1}{m}}\Bigr) \Bigr| .
--   $$
--
--   **The reduction `cloneTest`.** Split $2t+1$ copies as $A$ (copies $0, \dots, t-1$) and $B$ (copies $t, \dots, 2t$). With $V_z := (1 \otimes \langle z|) V$,
--
--   $$
--   \operatorname{cloneTest}(\Phi) := \tfrac12 \bigl( 1 + G_\Phi \bigr), \qquad G_\Phi := \sum_{z} (V_z^\dagger \otimes 1_B)\, \mathrm{SWAP}\, (V_z \otimes 1_B),
--   $$
--
--   where $\mathrm{SWAP}$ exchanges the output register of $\Phi$ with $B$. In coordinates, $\langle a, b | G_\Phi | a', b' \rangle = \sum_z \overline{V_{(b',z),a}}\, V_{(b,z),a'}$. This is the effect of running $\Phi$ on $A$ and swap-testing its output against $B$: $\operatorname{tr}\bigl(\operatorname{cloneTest}(\Phi)(\rho_A \otimes \sigma_B)\bigr) = \tfrac12\bigl(1 + \operatorname{tr}(\Phi(\rho)\sigma)\bigr)$.
-- source:
--   Molina–Vidick–Watrous, Optimal counterfeiting attacks and generalizations for Wiesner's quantum money, https://arxiv.org/abs/1202.4010; Ji–Liu–Song, Pseudorandom Quantum States, CRYPTO 2018, https://eprint.iacr.org/2018/544; Werner, Optimal cloning of pure states, https://arxiv.org/abs/quant-ph/9804001

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

/-!
# Quantum money: Wiesner's scheme, optimal cloning, and money from pseudorandom states

Finite-dimensional model, with the conventions of `Definitions.Def_CityPRS`: a register is a
finite type, a vector is a function to `ℂ`, an operator is a matrix; `t` copies of a state on
`Fin d` live on `Fin t → Fin d`, and `n` qubits live on `Fin n → Bool`.

* A **channel** (cloner, counterfeiter) from `In` to `Out` is given in Stinespring form: an
  environment register `Z` and an isometry `V : In → Out ⊗ Z`, `Φ(ρ) = tr_Z (V ρ V†)`. Every
  quantum channel has this form. `succ Φ ψ τ = ⟨τ|Φ(|ψ⟩⟨ψ|)|τ⟩ = ∑_z |(⟨τ| ⊗ ⟨z|) V |ψ⟩|²` is
  the probability that the output of `Φ` on the pure input `ψ` passes the projective test onto
  the pure state `τ`.
* **Wiesner's money** on `n` qubits: the key is `(θ, x) ∈ {0,1}^n × {0,1}^n`, the banknote is
  `⊗ᵢ H^{θᵢ}|xᵢ⟩`, and verification projects onto the banknote. A (simple) counterfeiter is a
  channel from one banknote register to two; `wiesnerAdv Φ` is the probability, over a uniform
  key, that both output registers pass verification (Molina–Vidick–Watrous, TQC 2012).
* An **ensemble** is a finite probability distribution over pure states on `Fin d`. It is an
  **`n`-design** if its `n`-copy moment `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|^{⊗n}` equals the `n`-copy Haar moment,
  which `CityPRS.haar n d` defines as `Π_sym / C(d+n−1, n)`. `cloneFid Φ` is the average
  probability that the output of a `t → t+1` cloner `Φ` on `ψᵢ^{⊗t}` passes the projective test
  onto `ψᵢ^{⊗(t+1)}` (Werner 1998).
* **Money from a state generator** `G` (Ji–Liu–Song, CRYPTO 2018): the banknote for key `k` is
  `φ_k`, and verification of `t + 1` registers projects onto `φ_k^{⊗(t+1)}`. A counterfeiter is
  a channel from `t` copies to `t + 1` registers; `moneyAdv G Φ` is its success probability
  over a uniform key. The counterfeiter outputs exactly `t + 1` registers and wins iff all pass
  (JLS18 allow `r ≥ t + 1` registers and count the accepted ones).

Fixed reduction:
* `cloneTest Φ`: the effect on `2t + 1` copies that runs `Φ` on the first `t` copies and
  swap-tests its `t + 1` output registers against the remaining `t + 1` copies.
-/

namespace CityQMoney

open scoped BigOperators Matrix ComplexOrder
open CityPRS

/-! ## Channels -/

/-- A quantum channel from `In` to `Out` in Stinespring form: environment register `Z` and
`V : In → Out ⊗ Z`; `Φ(ρ) = tr_Z (V ρ V†)`. -/
structure Channel (In Out : Type) where
  Z : Type
  [fintypeZ : Fintype Z]
  V : Matrix (Out × Z) In ℂ

attribute [instance] Channel.fintypeZ

/-- `V` is an isometry, `V† V = 1` (the channel is trace preserving). -/
def Channel.IsValid {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    (Φ : Channel In Out) : Prop :=
  ∀ a a' : In, ∑ q : Out × Φ.Z, star (Φ.V q a) * Φ.V q a' = if a = a' then 1 else 0

/-- `⟨τ|Φ(|ψ⟩⟨ψ|)|τ⟩ = ∑_z |∑_o conj(τ_o) (Vψ)_{(o,z)}|²`: the probability that the output of
`Φ` on input `ψ` passes the projective test onto `τ`. -/
noncomputable def succ {In Out : Type} [Fintype In] [Fintype Out] (Φ : Channel In Out)
    (ψ : In → ℂ) (τ : Out → ℂ) : ℝ :=
  ∑ z : Φ.Z, Complex.normSq (∑ o : Out, star (τ o) * ∑ a : In, Φ.V (o, z) a * ψ a)

/-! ## Wiesner's quantum money -/

/-- The single-qubit state `H^θ |x⟩`: a computational basis state if `θ = 0`, and
`(|0⟩ + (−1)^x |1⟩)/√2` if `θ = 1`. -/
noncomputable def wQubit (θ x : Bool) : Bool → ℂ :=
  fun y => if θ then (if x && y then -1 else 1) / (Real.sqrt 2 : ℂ) else if y = x then 1 else 0

/-- The `n`-qubit Wiesner banknote `⊗ᵢ H^{θᵢ}|xᵢ⟩`. -/
noncomputable def wNote {n : ℕ} (θ x : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun y => ∏ i, wQubit (θ i) (x i) (y i)

/-- `|ψ⟩ ⊗ |ψ⟩` on two copies of a register. -/
def twoCopies {ι : Type} (ψ : ι → ℂ) : ι × ι → ℂ := fun p => ψ p.1 * ψ p.2

/-- Success probability of the counterfeiter `Φ` against `n`-qubit Wiesner money: over a
uniform key `(θ, x)`, the probability that both output registers pass verification. -/
noncomputable def wiesnerAdv {n : ℕ}
    (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool))) : ℝ :=
  avgR (fun k : (Fin n → Bool) × (Fin n → Bool) =>
    succ Φ (wNote k.1 k.2) (twoCopies (wNote k.1 k.2)))

/-! ## Ensembles, designs and cloning -/

/-- A finite ensemble of pure states on `Fin d`: state `ψ i` with probability `p i`. -/
structure Ensemble (d : ℕ) where
  I : Type
  [fintypeI : Fintype I]
  p : I → ℝ
  ψ : I → Fin d → ℂ

attribute [instance] Ensemble.fintypeI

/-- `p` is a probability distribution and every `ψ i` is a unit vector. -/
def Ensemble.IsValid {d : ℕ} (S : Ensemble d) : Prop :=
  (∀ i, 0 ≤ S.p i) ∧ ∑ i, S.p i = 1 ∧ ∀ i, IsUnitVec (S.ψ i)

/-- The `n`-copy moment `∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|^{⊗n}`. -/
noncomputable def Ensemble.moment {d : ℕ} (S : Ensemble d) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun x y => ∑ i, (S.p i : ℂ) * (tens (S.ψ i) x * star (tens (S.ψ i) y))

/-- `S` is a (complex projective, weighted) `n`-design: its `n`-copy moment is the `n`-copy
Haar moment `haar n d = Π_sym / C(d+n−1, n)`. -/
def Ensemble.IsDesign {d : ℕ} (S : Ensemble d) (n : ℕ) : Prop := S.moment n = haar n d

/-- Average `t → t+1` cloning fidelity of `Φ` over the ensemble `S`:
`∑ᵢ pᵢ ⟨ψᵢ^{⊗(t+1)}|Φ(|ψᵢ⟩⟨ψᵢ|^{⊗t})|ψᵢ^{⊗(t+1)}⟩`. -/
noncomputable def cloneFid {d t : ℕ} (S : Ensemble d)
    (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) : ℝ :=
  ∑ i, S.p i * succ Φ (tens (S.ψ i)) (tens (S.ψ i))

/-! ## Quantum money from a state generator -/

/-- Counterfeiting advantage against the money scheme of `G`: over a uniform key `k`, the
probability that the output of `Φ` on `φ_k^{⊗t}` passes the projective verification onto
`φ_k^{⊗(t+1)}`. -/
noncomputable def moneyAdv {K : Type} [Fintype K] {d t : ℕ} (G : StateGen K d)
    (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) : ℝ :=
  avgR (fun k => succ Φ (tens (G.φ k)) (tens (G.φ k)))

/-- The first `t` of `2t + 1` copies. -/
def firstCopies {d t : ℕ} (x : Fin (2 * t + 1) → Fin d) : Fin t → Fin d :=
  fun i => x ⟨i.1, by omega⟩

/-- The last `t + 1` of `2t + 1` copies. -/
def lastCopies {d t : ℕ} (x : Fin (2 * t + 1) → Fin d) : Fin (t + 1) → Fin d :=
  fun j => x ⟨t + j.1, by omega⟩

/-- Fixed reduction (PRS ⇒ quantum money): run `Φ` on the first `t` copies and swap-test its
`t + 1` output registers against the last `t + 1` copies. With `A` the first `t` copies and `B`
the last `t + 1`, this is the effect `E = (1 + G_Φ)/2`, where
`G_Φ = (Φ† ⊗ id_B)(SWAP) = ∑_z (V_z† ⊗ 1_B) SWAP (V_z ⊗ 1_B)`, `V_z = (1 ⊗ ⟨z|) V`, has entries
`G_Φ ((a,b),(a',b')) = ∑_z conj(V_{(b',z),a}) V_{(b,z),a'}`. It satisfies
`tr(E (ρ ⊗ σ)) = (1 + tr(Φ(ρ) σ))/2`. -/
noncomputable def cloneTest {d t : ℕ} (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) :
    Matrix (Fin (2 * t + 1) → Fin d) (Fin (2 * t + 1) → Fin d) ℂ :=
  fun x y => (1 / 2 : ℂ) * ((if x = y then 1 else 0) +
    ∑ z : Φ.Z, star (Φ.V (lastCopies y, z) (firstCopies x)) *
      Φ.V (lastCopies x, z) (firstCopies y))

end CityQMoney


