-- Prove2me | Definitions.hex_ef.hex_a6.Def_EntPurification_LOq
-- name    : EntPurification_LOq
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:59.05816+00:00
-- url     : https://prove2.me/theorems/efa6307b-5b26-5629-a31b-955e10815498
-- title:
--   LOq protocols (local operations assisted by $m$ qubits of communication) and the formation cost $E_{LOq}$ (Eq. (1))
-- statement:
--   * **LOq protocol.** `IsLOq m L` says that the map $L$ from operators on $A\otimes B$ to operators on $A'\otimes B'$ is a finite composition of steps on Alice's current system and Bob's current system: a TCP map of Alice (any finite output: ancillas, measurements into classical registers and discarding included) tensored with the identity on Bob; the same for Bob; or a transmission of a $q$-qubit register from Alice to Bob or from Bob to Alice, which costs $q$. The total cost is at most $m$. Communication is never free; cost 0 gives strictly local operations $S_A\otimes S_B$.
--   * **$E_{LOq}$ (Eq. (1)).** A rate $R$ is achievable at accuracy $\varepsilon$ if there are $m_n,c_n\in\mathbb N$ with $c_n/n\to0$, $\limsup m_n/n\le R$, and, for all large $n$, an LOq protocol of cost $\le c_n$ mapping $|\Psi^-\rangle\langle\Psi^-|^{\otimes m_n}$ (Alice holding the first qubit of each singlet) to a state within Bures distance $\varepsilon$ of $\rho^{\otimes n}$. $R(\varepsilon)$ is the infimum of achievable rates and $E_{LOq}(\rho)=\lim_{\varepsilon\to0^+}R(\varepsilon)=\sup_{\varepsilon>0}R(\varepsilon)\in[0,\infty]$.
--
--   **Formalization Note** "Using $o(n)$ quantum communication" in Eq. (1) is a condition on a sequence of protocols, so Eq. (1) is read as above (a declared reading in every statement that uses $E_{LOq}$). The value lies in $\mathbb R_{\ge0}\cup\{\infty\}$, so an empty set of achievable rates gives $\infty$, not a junk $0$. Classical communication is counted as qubits, as the paper does (p. 1).
-- source:
--   arXiv:quant-ph/0202044v3, Sec. I, Eq. (1), p. 1; Lemma 2 (p. 4); Lemma 3 (p. 7)

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Sec. I, Eq. (1), p. 1; Lemma 2 (p. 4); Lemma 3 (p. 7).

**LOq protocols.** Local operations assisted by `m` qubits of (two-way) communication. A protocol
is a finite composition of steps on Alice's current system and Bob's current system (finite
types): a local TCP map of Alice tensored with the identity on Bob (any finite output, so
ancillas, measurements with classical registers and discarding are included), the same for Bob,
or the transmission of a `q`-qubit register `Fin q → Fin 2` from Alice to Bob or from Bob to
Alice, which costs `q`. `IsLOq m L` says that the map `L` is realized by such a protocol of total
cost at most `m`. Communication is never free: classical messages are sent as qubits ("we may as
well call all communication quantum communication", p. 1). Cost `0` gives the strictly local
operations.

**`E_LOq` (Eq. (1)), declared reading.** "Using `o(n)` quantum communication" is read as a
condition on a sequence of protocols: for `ε > 0`, a rate `R` is achievable if there are
`m_n, c_n ∈ ℕ` with `c_n / n → 0`, `limsup m_n / n ≤ R`, and, for all large `n`, an LOq protocol of
cost `≤ c_n` mapping `|Ψ⁻⟩⟨Ψ⁻|^{⊗m_n}` (Alice holding the first qubit of every singlet) to a state
within Bures distance `ε` of `ρ^{⊗n}`. `R(ε)` is the infimum of achievable rates and
`E_LOq(ρ) = lim_{ε→0⁺} R(ε) = sup_{ε>0} R(ε)`, valued in `ℝ≥0∞` (`⊤` if nothing is achievable).
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- Move the register `Q` from Alice (`(A × Q) × B`) to Bob (`A × (Q × B)`). -/
def sendAB {A Q B : Type} (X : Matrix ((A × Q) × B) ((A × Q) × B) ℂ) :
    Matrix (A × (Q × B)) (A × (Q × B)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc A Q B) (Equiv.prodAssoc A Q B) X

/-- Move the register `Q` from Bob (`A × (Q × B)`) to Alice (`(A × Q) × B`). -/
def sendBA {A Q B : Type} (X : Matrix (A × (Q × B)) (A × (Q × B)) ℂ) :
    Matrix ((A × Q) × B) ((A × Q) × B) ℂ :=
  Matrix.reindex (Equiv.prodAssoc A Q B).symm (Equiv.prodAssoc A Q B).symm X

/-- `IsLOq m L`: the map `L` from operators on `A ⊗ B` to operators on `A' ⊗ B'` is a local
operation assisted by at most `m` qubits of two-way communication (see the module docstring). -/
inductive IsLOq : ℕ → {A B A' B' : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] →
    [DecidableEq B] → [Fintype A'] → [DecidableEq A'] → [Fintype B'] → [DecidableEq B'] →
    (Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ) → Prop
  /-- Alice applies a TCP map `N : A → A'`. -/
  | localA {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
      [Fintype B] [DecidableEq B] (N : QChannel A A') :
      IsLOq 0 (fun X : Matrix (A × B) (A × B) ℂ => chanA N X)
  /-- Bob applies a TCP map `N : B → B'`. -/
  | localB {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype B'] [DecidableEq B'] (N : QChannel B B') :
      IsLOq 0 (fun X : Matrix (A × B) (A × B) ℂ => chanB N X)
  /-- Alice sends `q` qubits to Bob. -/
  | toBob {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (q : ℕ) :
      IsLOq q (fun X : Matrix ((A × (Fin q → Fin 2)) × B) ((A × (Fin q → Fin 2)) × B) ℂ =>
        sendAB X)
  /-- Bob sends `q` qubits to Alice. -/
  | toAlice {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (q : ℕ) :
      IsLOq q (fun X : Matrix (A × ((Fin q → Fin 2) × B)) (A × ((Fin q → Fin 2) × B)) ℂ =>
        sendBA X)
  /-- Steps compose; costs add. -/
  | comp {A B A' B' A'' B'' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype A''] [DecidableEq A'']
      [Fintype B''] [DecidableEq B''] {m₁ m₂ : ℕ}
      {L₁ : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ}
      {L₂ : Matrix (A' × B') (A' × B') ℂ → Matrix (A'' × B'') (A'' × B'') ℂ} :
      IsLOq m₁ L₁ → IsLOq m₂ L₂ → IsLOq (m₁ + m₂) (L₂ ∘ L₁)
  /-- A protocol of cost at most `m` has cost at most any `m' ≥ m`. -/
  | mono {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] {m m' : ℕ}
      {L : Matrix (A × B) (A × B) ℂ → Matrix (A' × B') (A' × B') ℂ} :
      IsLOq m L → m ≤ m' → IsLOq m' L

/-- `|Ψ⁻⟩⟨Ψ⁻|^{⊗m}`: `m` singlets, Alice holding the first qubit of each. -/
noncomputable def singletPow (m : ℕ) :
    Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ :=
  tensorPow (proj singlet) m

/-- Rate `R` is achievable at accuracy `ε` for `ρ` with `o(n)` communication (declared reading
of Eq. (1)). -/
def AchievableRate {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (ε : ℝ) (R : ℝ≥0∞) : Prop :=
  ∃ (m c : ℕ → ℕ), Tendsto (fun n => (c n : ℝ) / n) atTop (𝓝 0) ∧
    limsup (fun n => (m n : ℝ≥0∞) / n) atTop ≤ R ∧
    ∀ᶠ n in atTop, ∃ L : Matrix ((Fin (m n) → Fin 2) × (Fin (m n) → Fin 2))
        ((Fin (m n) → Fin 2) × (Fin (m n) → Fin 2)) ℂ →
        Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ,
      IsLOq (c n) L ∧ bures (L (singletPow (m n))) (tensorPow ρ n) ≤ ε

/-- `R(ε)`: the infimum of the achievable rates at accuracy `ε` (`⊤` if there is none). -/
noncomputable def costAt {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (ε : ℝ) : ℝ≥0∞ :=
  sInf {R | AchievableRate ρ ε R}

/-- **Eq. (1), p. 1.** The LOq formation cost `E_LOq(ρ) = lim_{ε→0} R(ε) = sup_{ε>0} R(ε)`
(`R` is nonincreasing in `ε`). -/
noncomputable def ELOq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ≥0∞ :=
  ⨆ ε > (0 : ℝ), costAt ρ ε

end EntPurification


