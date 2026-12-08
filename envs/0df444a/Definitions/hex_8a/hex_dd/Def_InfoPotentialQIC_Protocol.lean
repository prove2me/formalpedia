-- Prove2me | Definitions.hex_8a.hex_dd.Def_InfoPotentialQIC_Protocol
-- name    : InfoPotentialQIC_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:37.369592+00:00
-- url     : https://prove2.me/theorems/8add0604-f8dd-53b9-ab1c-a32f73e316e4
-- title:
--   Pure and safe quantum protocols, QCC, $q_A$, $q_B$, worst-case error, QIC, $\mathrm{QCC}_r$, $\mathrm{QIC}_r$, the $k$-fold task, and the protocol potential
-- statement:
--   **Definition 2.7.** Alice and Bob receive $x\in X$, $y\in Y$ (finite sets). A **pure protocol** starts with an input-independent, possibly entangled unit vector $|\theta\rangle_{A_0B_0}$ on arbitrary finite workspaces; Alice holds $X A_0$ in state $|x\rangle$, Bob $YB_0$ in state $|y\rangle$. Each message $i$ is sent by either party (in any order): the sender applies an isometry from his or her whole current register onto a retained register $W_i$ times a message register $C_i$ of $q_i$ qubits ($q_i=0$ allowed), and $C_i$ joins the receiver's register. After the last message Bob measures his register with a POVM whose outcome is the output. $\mathrm{QCC}(\Pi)=\sum_iq_i$; $q_A(\Pi)$, $q_B(\Pi)$ are the sums over Alice→Bob and Bob→Alice messages (Section 7.3). A **safe** protocol keeps the input registers unchanged and uses them only as controls: its isometries are $\sum_x|x\rangle\langle x|\otimes U_x$ (Alice) and $\sum_y|y\rangle\langle y|\otimes U_y$ (Bob) with $U_x,U_y$ isometries of the workspaces, and its POVM is $y$-controlled.
--
--   **Definitions 2.9, 2.15.** $\Pr[\Pi(x,y)=o]=\langle\psi_{xy}|I\otimes E_o|\psi_{xy}\rangle$ for the final state $\psi_{xy}$ and Bob's POVM $(E_o)$; $\Pi$ computes $f$ with worst-case error at most $\varepsilon$ if $\Pr[\Pi(x,y)\ne f(x,y)]\le\varepsilon$ for **every** input. $P_r(f,\varepsilon)$ is the set of valid pure protocols with at most $r$ messages and worst-case error at most $\varepsilon$; $\mathrm{QCC}_r(f,\varepsilon)=\inf_{\Pi\in P_r(f,\varepsilon)}\mathrm{QCC}(\Pi)$.
--
--   **Definitions 2.8, 2.10, 2.12.** For an input distribution $\mu$, $|\Psi^\mu_0\rangle=\sum_{x,y}\sqrt{\mu(x,y)}\,|x\rangle_{R_X}|y\rangle_{R_Y}|x\rangle_X|y\rangle_Y|\theta\rangle$; $\Psi^\mu_i$ is the global state after preparation of message $i$, on $RW_iC_iS_i$ ($S_i$ the receiver's register before receipt), and
--   $$\mathrm{QIC}(\Pi,\mu)=\tfrac12\sum_iI(R_XR_Y:C_i\mid S_i)_{\Psi^\mu_i},\qquad \mathrm{QIC}_r(f,\mu,\varepsilon)=\inf_{\Pi\in P_r(f,\varepsilon)}\mathrm{QIC}(\Pi,\mu).$$
--   The QIC and error of a safe protocol are those of the pure protocol it denotes.
--
--   **Section 7.2.** For $f^{\times k}$, Alice gets $x=(x(1),\dots,x(k))$, Bob $y$, Bob outputs $Z\in\{0,1\}^k$, and the requirement is $\Pr[Z_j\ne f(x(j),y(j))]\le\varepsilon$ for every joint input and every $j$ (errors may be correlated); $\mathrm{QCC}_r(f^{\times k},\varepsilon)$ is the least communication with at most $r$ messages in total.
--
--   **Definition 3.6.** For a safe protocol, a reference $\alpha$ on $T=R_X$ and a distribution $\mu$, $\rho_i$ is the coherent global state just after message $i$ has been received ($\rho_0$ the initial state), $K=R_YY$ together with Bob's registers (including a message just received), and $V(\rho_i)=V((\rho_i)_{TK},T,K)$. $\sum_{i\in I_A}(V(\rho_i)-V(\rho_{i-1}))$ sums over the Alice→Bob messages.
--
--   **Formalization Note** Registers are finite types with decidable equality (`Reg`); a $q$-qubit message register is `Fin (2^q)`. A protocol is an inductive list of message steps (`Steps`), so the number of messages, the senders and the register sizes are arbitrary. Validity (`IsValid`) requires $\theta$ to be a unit vector, every $U$ to satisfy $U^\dagger U=I$ for every control value, and the final measurement to be a POVM. The infima are `sInf` of a set of natural numbers ($\mathrm{QCC}_r$) or of reals ($\mathrm{QIC}_r$, a set bounded below by $0$).
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Definitions 2.7–2.10, 2.12, pp. 8–9; Definitions 2.15, 2.16, p. 9; Definition 3.6, p. 13; Section 7.2, p. 24; Section 7.3, p. 25

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

/-!
# Pure quantum communication protocols, safe protocols, QCC, QIC, worst-case error and the protocol
potential

Yao and Zhou, arXiv:2609.39328v2, Definitions 2.7–2.10 and 2.12 (pp. 8–9), Definition 3.6 (p. 13),
Section 7.2 (the task `f^{×k}`, p. 24) and Section 7.3 (`q_A`, `q_B`, p. 25).

**Model (Definition 2.7).** A register is a finite type (`Reg`: a type with `Fintype` and `DecidableEq` instances). Alice holds a register `A`
and Bob a register `B`. A protocol is a finite sequence of messages, built by the inductive type
`Steps`:

* `alice W q U rest`: Alice applies an isometry `U : A → W ⊗ C`, `C = (ℂ²)^{⊗q}` (`Fin (2^q)`, i.e.
  `q` qubits; `q = 0` is an empty message), keeps `W` and sends `C`; Bob's register becomes `B ⊗ C`;
* `bob W q U rest`: symmetrically, Bob applies `U : B → W ⊗ C`, keeps `W`, sends `C`; Alice's
  register becomes `A ⊗ C`;
* `done E`: Bob measures his final register with the POVM `E`.

Either party may send first, there is no alternation requirement, and registers may grow
arbitrarily (finite-dimensional private workspaces). Each transmission is one message.

In a `Steps X Y O A B` the isometries of Alice may be controlled by a classical value `x : X` and
those of Bob (and his final POVM) by `y : Y`. A **pure protocol** (`PureProtocol X Y O`) uses no
controls (`X = Y = Unit` in its steps); its inputs are loaded into the registers: Alice starts with
`X ⊗ A₀`, Bob with `Y ⊗ B₀`, in the state `|x⟩_X |y⟩_Y |θ⟩_{A₀B₀}`, where `θ` is an arbitrary,
input-independent, possibly entangled unit vector, and all later isometries act on the whole
registers (the input registers may be modified). A **safe protocol** (`SafeProtocol X Y O`) keeps
its input registers unchanged and uses them only as controls; it is described by controlled steps
on the workspaces, and `SafeProtocol.toPure` is the pure protocol it denotes (the input registers
adjoined, each controlled isometry `Σ_x |x⟩⟨x| ⊗ U_x`).
-/

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

noncomputable section

namespace InfoPotentialQIC

/-- A register: a finite type (with decidable equality). Its Hilbert space is `ℂ^carrier`. -/
structure Reg where
  carrier : Type
  [fin : Fintype carrier]
  [deq : DecidableEq carrier]

attribute [instance] Reg.fin Reg.deq

instance : CoeSort Reg Type := ⟨Reg.carrier⟩

/-- The register with carrier `α`. -/
abbrev Reg.of (α : Type) [Fintype α] [DecidableEq α] : Reg := ⟨α⟩

/-- The message steps of a protocol (Definition 2.7), indexed by Alice's and Bob's current
registers. Alice's isometries may be controlled by `x : X`, Bob's isometries and his final POVM by
`y : Y`; the final POVM has outcomes in `O`. -/
inductive Steps (X Y O : Type) : Reg → Reg → Type 1 where
  /-- Bob measures his register `B` with the POVM `E y` (outcomes in `O`). -/
  | done {A B : Reg} (E : Y → O → Matrix B B ℂ) : Steps X Y O A B
  /-- Alice applies the isometry `U x : A → W ⊗ C` (`C` = `q` qubits) and sends `C` to Bob. -/
  | alice {A B : Reg} (W : Reg) (q : ℕ)
      (U : X → Matrix (W × Fin (2 ^ q)) A ℂ)
      (rest : Steps X Y O W (Reg.of (B × Fin (2 ^ q)))) : Steps X Y O A B
  /-- Bob applies the isometry `U y : B → W ⊗ C` (`C` = `q` qubits) and sends `C` to Alice. -/
  | bob {A B : Reg} (W : Reg) (q : ℕ)
      (U : Y → Matrix (W × Fin (2 ^ q)) B ℂ)
      (rest : Steps X Y O (Reg.of (A × Fin (2 ^ q))) W) : Steps X Y O A B

namespace Steps

variable {X Y O : Type}

/-- Number of messages `m`. -/
def numMessages : {A B : Reg} → Steps X Y O A B → ℕ
  | _, _, done _ => 0
  | _, _, alice _ _ _ rest => rest.numMessages + 1
  | _, _, bob _ _ _ rest => rest.numMessages + 1

/-- The message sizes `q_1, …, q_m` (qubits), in order. -/
def sizes : {A B : Reg} → Steps X Y O A B → List ℕ
  | _, _, done _ => []
  | _, _, alice _ q _ rest => q :: rest.sizes
  | _, _, bob _ q _ rest => q :: rest.sizes

/-- The senders of the messages in order: `true` for Alice → Bob, `false` for Bob → Alice. -/
def senders : {A B : Reg} → Steps X Y O A B → List Bool
  | _, _, done _ => []
  | _, _, alice _ _ _ rest => true :: rest.senders
  | _, _, bob _ _ _ rest => false :: rest.senders

/-- Qubits sent from Alice to Bob, `q_A`. -/
def qA : {A B : Reg} → Steps X Y O A B → ℕ
  | _, _, done _ => 0
  | _, _, alice _ q _ rest => q + rest.qA
  | _, _, bob _ _ _ rest => rest.qA

/-- Qubits sent from Bob to Alice, `q_B`. -/
def qB : {A B : Reg} → Steps X Y O A B → ℕ
  | _, _, done _ => 0
  | _, _, alice _ _ _ rest => rest.qB
  | _, _, bob _ q _ rest => q + rest.qB

/-- Alice's final register. -/
def finA : {A B : Reg} → Steps X Y O A B → Reg
  | A, _, done _ => A
  | _, _, alice _ _ _ rest => rest.finA
  | _, _, bob _ _ _ rest => rest.finA

/-- Bob's final register. -/
def finB : {A B : Reg} → Steps X Y O A B → Reg
  | _, B, done _ => B
  | _, _, alice _ _ _ rest => rest.finB
  | _, _, bob _ _ _ rest => rest.finB

/-- Bob's final POVM `E y o` on his final register. -/
def finalMeas : {A B : Reg} → (s : Steps X Y O A B) → Y → O → Matrix s.finB s.finB ℂ
  | _, _, done E => E
  | _, _, alice _ _ _ rest => rest.finalMeas
  | _, _, bob _ _ _ rest => rest.finalMeas

/-- Execution on fixed control values `x, y`: the final pure state on `finA ⊗ finB` reached from
the state `ψ` on `A ⊗ B` (each message register joins the receiver's register). -/
def run (x : X) (y : Y) : {A B : Reg} → (s : Steps X Y O A B) → (A × B → ℂ) →
    (s.finA × s.finB → ℂ)
  | _, _, done _, ψ => ψ
  | _, _, alice _ _ U rest, ψ =>
      rest.run x y (fun p => ∑ a, U x (p.1, p.2.2) a * ψ (a, p.2.1))
  | _, _, bob _ _ U rest, ψ =>
      rest.run x y (fun p => ∑ b, U y (p.2, p.1.2) b * ψ (p.1.1, b))

/-- Validity: every isometry is an isometry (`U† U = I`) for every control value, and every final
measurement is a POVM (positive semidefinite effects summing to `I`). -/
def IsValid [Fintype O] : {A B : Reg} → Steps X Y O A B → Prop
  | _, _, done E => ∀ y, (∀ o, (E y o).PosSemidef) ∧ ∑ o, E y o = 1
  | _, _, alice _ _ U rest => (∀ x, IsIsometry (U x)) ∧ rest.IsValid
  | _, _, bob _ _ U rest => (∀ y, IsIsometry (U y)) ∧ rest.IsValid

/-- The pure (uncontrolled) steps denoted by controlled steps once the input registers are adjoined:
given identifications `A' ≃ X × A`, `B' ≃ Y × B`, every controlled isometry becomes
`Σ_x |x⟩⟨x| ⊗ U_x` (input register kept unchanged), and the final POVM `Σ_y |y⟩⟨y| ⊗ E_y`. -/
def toPure [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    {A B : Reg} → Steps X Y O A B →
    (A' B' : Reg) → (A' ≃ X × A) → (B' ≃ Y × B) → Steps Unit Unit O A' B'
  | _, _, done E, _, _, _, eB => done (fun _ o b1 b2 =>
      if (eB b1).1 = (eB b2).1 then E (eB b1).1 o (eB b1).2 (eB b2).2 else 0)
  | _, _, alice W q U rest, _, B', eA, eB =>
      alice (Reg.of (X × W)) q
        (fun _ xwc a' => if xwc.1.1 = (eA a').1 then U xwc.1.1 (xwc.1.2, xwc.2) (eA a').2 else 0)
        (rest.toPure (Reg.of (X × W)) (Reg.of (B' × Fin (2 ^ q))) (Equiv.refl _)
          ((Equiv.prodCongr eB (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  | _, _, bob W q U rest, A', _, eA, eB =>
      bob (Reg.of (Y × W)) q
        (fun _ ywc b' => if ywc.1.1 = (eB b').1 then U ywc.1.1 (ywc.1.2, ywc.2) (eB b').2 else 0)
        (rest.toPure (Reg.of (A' × Fin (2 ^ q))) (Reg.of (Y × W))
          ((Equiv.prodCongr eA (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)) (Equiv.refl _))

/-- The conditional mutual information terms `I(R : C_i | S_i)_{Ψ_i}` of Definition 2.10, for
uncontrolled steps run on a global vector `Ψ` on `R ⊗ A ⊗ B` (`R` a reference never acted on).
For message `i`, `Ψ_i` is the global state after its preparation, on `R W_i C_i S_i`: `W_i` is the
sender's retained register, `C_i` the message, `S_i` the receiver's register before receipt. -/
def qicTerms {R : Type} [Fintype R] [DecidableEq R] :
    {A B : Reg} → Steps Unit Unit O A B → (R × (A × B) → ℂ) → List ℝ
  | _, _, done _, _ => []
  | _, B, alice W q U rest, Ψ =>
      let Φ : R × (W × (B × Fin (2 ^ q))) → ℂ :=
        fun p => ∑ a, U () (p.2.1, p.2.2.2) a * Ψ (p.1, (a, p.2.2.1))
      condMutualInfo (T := R) (K := B) (C := Fin (2 ^ q))
          (reduce (fun p : (R × (B × Fin (2 ^ q))) × W => Φ (p.1.1, (p.2, p.1.2)))) ::
        rest.qicTerms Φ
  | A, _, bob W q U rest, Ψ =>
      let Φ : R × ((A × Fin (2 ^ q)) × W) → ℂ :=
        fun p => ∑ b, U () (p.2.2, p.2.1.2) b * Ψ (p.1, (p.2.1.1, b))
      condMutualInfo (T := R) (K := A) (C := Fin (2 ^ q))
          (reduce (fun p : (R × (A × Fin (2 ^ q))) × W => Φ (p.1.1, ((p.1.2.1, p.1.2.2), p.2)))) ::
        rest.qicTerms Φ

/-- For controlled (safe) steps and an input distribution `μ`, the reduced state on
`T ⊗ K = R_X ⊗ (R_Y ⊗ Y ⊗ B)` of the coherent global state
`Σ_{x,y} √μ(x,y) |x⟩_{R_X} |y⟩_{R_Y} |x⟩_X |y⟩_Y |F x y⟩_{AB}`, where `F x y` is the workspace state
on input `(x, y)` (Alice's registers `X A` are traced out). -/
def cohTK [Fintype X] [DecidableEq X] [DecidableEq Y] {A B : Reg} (μ : X × Y → ℝ)
    (F : X → Y → A × B → ℂ) : Matrix (X × (Y × (Y × B))) (X × (Y × (Y × B))) ℂ :=
  reduce (fun p : (X × (Y × (Y × B))) × (X × A) =>
    if p.2.1 = p.1.1 ∧ p.1.2.2.1 = p.1.2.1 then
      (Real.sqrt (μ (p.1.1, p.1.2.1)) : ℂ) * F p.1.1 p.1.2.1 (p.2.2, p.1.2.2.2)
    else 0)

/-- The protocol potentials of Definition 3.6 for controlled (safe) steps: the list
`V(ρ_0), V(ρ_1), …, V(ρ_m)` where `ρ_i` is the coherent global state just after the `i`-th message
has been received (`ρ_0` the initial state), `T = R_X`, `K = R_Y Y` and Bob's registers (including
a message just received), `V(ρ_i) = V((ρ_i)_{TK}, T, K)` with reference `α` on `T`. `F` is the
family of workspace states on each input at the start. -/
def potentials [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (α : Matrix X X ℂ)
    (μ : X × Y → ℝ) :
    {A B : Reg} → Steps X Y O A B → (X → Y → A × B → ℂ) → List ℝ
  | _, _, done _, F => [infoPotential α (cohTK μ F)]
  | _, _, alice _ _ U rest, F =>
      infoPotential α (cohTK μ F) ::
        rest.potentials α μ (fun x y p => ∑ a, U x (p.1, p.2.2) a * F x y (a, p.2.1))
  | _, _, bob _ _ U rest, F =>
      infoPotential α (cohTK μ F) ::
        rest.potentials α μ (fun x y p => ∑ b, U y (p.2, p.1.2) b * F x y (p.1.1, b))

end Steps

/-! ### Pure protocols -/

/-- A pure quantum protocol (Definition 2.7) with inputs `x ∈ X` (Alice), `y ∈ Y` (Bob) and output
in `O` produced by Bob: arbitrary finite workspaces `A₀, B₀`, an input-independent initial vector
`θ` on `A₀ ⊗ B₀` (prior entanglement allowed), and uncontrolled message steps starting from Alice's
register `X ⊗ A₀` and Bob's register `Y ⊗ B₀`. -/
structure PureProtocol (X Y O : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] where
  A0 : Reg
  B0 : Reg
  θ : A0 × B0 → ℂ
  steps : Steps Unit Unit O (Reg.of (X × A0)) (Reg.of (Y × B0))

namespace PureProtocol

variable {X Y O : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Validity: `θ` is a unit vector, every isometry is an isometry and the final measurement is a
POVM. -/
def IsValid [Fintype O] (P : PureProtocol X Y O) : Prop := IsUnitVec P.θ ∧ P.steps.IsValid

/-- Number of messages. -/
def numMessages (P : PureProtocol X Y O) : ℕ := P.steps.numMessages

/-- Communication cost `QCC(P) = Σ_i q_i` (Definition 2.7). -/
def QCC (P : PureProtocol X Y O) : ℕ := P.steps.sizes.sum

/-- Qubits sent from Alice to Bob, `q_A(P)` (Section 7.3). -/
def qA (P : PureProtocol X Y O) : ℕ := P.steps.qA

/-- Qubits sent from Bob to Alice, `q_B(P)` (Section 7.3). -/
def qB (P : PureProtocol X Y O) : ℕ := P.steps.qB

/-- The initial global vector on input `(x, y)`: `|x⟩_X |y⟩_Y |θ⟩_{A₀B₀}`. -/
def initVec (P : PureProtocol X Y O) (x : X) (y : Y) :
    (Reg.of (X × P.A0)) × (Reg.of (Y × P.B0)) → ℂ :=
  fun p => if p.1.1 = x ∧ p.2.1 = y then P.θ (p.1.2, p.2.2) else 0

/-- The final global vector on input `(x, y)`, before Bob's measurement. -/
def finalVec (P : PureProtocol X Y O) (x : X) (y : Y) : P.steps.finA × P.steps.finB → ℂ :=
  P.steps.run () () (P.initVec x y)

/-- `Pr[P(x, y) = o] = ⟨ψ_xy| I ⊗ E_o |ψ_xy⟩` for Bob's final POVM `E`. -/
def outputProb (P : PureProtocol X Y O) (x : X) (y : Y) (o : O) : ℝ :=
  (∑ ab : P.steps.finA × P.steps.finB, ∑ b' : P.steps.finB,
      conj (P.finalVec x y ab) * P.steps.finalMeas () o ab.2 b' * P.finalVec x y (ab.1, b')).re

/-- `Pr[P(x, y) ≠ f(x, y)]`. -/
def errorProb [Fintype O] [DecidableEq O] (P : PureProtocol X Y O) (f : X → Y → O) (x : X) (y : Y) :
    ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o => o ≠ f x y), P.outputProb x y o

/-- Worst-case error at most `ε` (Definitions 2.9, 2.15): `Pr[P(x,y) ≠ f(x,y)] ≤ ε` for every
input `(x, y)`. -/
def ComputesWithin [Fintype O] [DecidableEq O] (P : PureProtocol X Y O) (f : X → Y → O) (ε : ℝ) :
    Prop :=
  ∀ x y, P.errorProb f x y ≤ ε

/-- The canonical initial purification (Definition 2.8)
`|Ψ^μ_0⟩ = Σ_{x,y} √μ(x,y) |x⟩_{R_X} |y⟩_{R_Y} |x⟩_X |y⟩_Y |θ⟩_{A₀B₀}`, on `R ⊗ (A ⊗ B)` with
`R = R_X R_Y = X × Y`. -/
def cohInit (P : PureProtocol X Y O) (μ : X × Y → ℝ) :
    (X × Y) × ((Reg.of (X × P.A0)) × (Reg.of (Y × P.B0))) → ℂ :=
  fun p => if p.2.1.1 = p.1.1 ∧ p.2.2.1 = p.1.2 then
    (Real.sqrt (μ p.1) : ℂ) * P.θ (p.2.1.2, p.2.2.2) else 0

/-- Quantum information complexity (Definition 2.10):
`QIC(P, μ) = ½ Σ_i I(R_X R_Y : C_i | S_i)_{Ψ^μ_i}` (bits). -/
def QIC (P : PureProtocol X Y O) (μ : X × Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (P.steps.qicTerms (P.cohInit μ)).sum

/-- `Pr[Z_j ≠ f(x(j), y(j))]` for a protocol for the `k`-fold task `f^{×k}` (Section 7.2): inputs
`x = (x(1), …, x(k))`, `y = (y(1), …, y(k))`, Bob outputs `Z ∈ Bool^k`. -/
def coordErrorProb {X₁ Y₁ : Type} {k : ℕ} [Fintype X₁] [Fintype Y₁] [DecidableEq X₁] [DecidableEq Y₁]
    (P : PureProtocol (Fin k → X₁) (Fin k → Y₁) (Fin k → Bool)) (f : X₁ → Y₁ → Bool)
    (x : Fin k → X₁) (y : Fin k → Y₁) (j : Fin k) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o : Fin k → Bool => o j ≠ f (x j) (y j)), P.outputProb x y o

end PureProtocol

/-- Input distributions on `X × Y`. -/
def IsDist {Z : Type} [Fintype Z] (μ : Z → ℝ) : Prop := (∀ z, 0 ≤ μ z) ∧ ∑ z, μ z = 1

/-- `QCC_r(f, ε) = inf { QCC(P) : P ∈ P_r(f, ε) }` (Definition 2.9): pure protocols with at most `r`
messages and worst-case error at most `ε`. -/
def QCCr {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (r : ℕ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ P : PureProtocol X Y Bool, P.IsValid ∧ P.numMessages ≤ r ∧
    P.ComputesWithin f ε ∧ P.QCC = n}

/-- `QIC_r(f, μ, ε) = inf { QIC(P, μ) : P ∈ P_r(f, ε) }` (Definition 2.12): information charged
under `μ`, correctness required on every input. -/
def QICr {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (μ : X × Y → ℝ) (r : ℕ) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ P : PureProtocol X Y Bool, P.IsValid ∧ P.numMessages ≤ r ∧
    P.ComputesWithin f ε ∧ P.QIC μ = v}

/-- `QCC_r(f^{×k}, ε)` (Section 7.2): the least communication of a pure protocol with at most `r`
messages in total whose `j`-th output is wrong with probability at most `ε`, for every joint input
and every `j` (errors may be correlated). -/
def QCCrKfold {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (k r : ℕ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ P : PureProtocol (Fin k → X) (Fin k → Y) (Fin k → Bool), P.IsValid ∧
    P.numMessages ≤ r ∧ (∀ x y j, P.coordErrorProb f x y j ≤ ε) ∧ P.QCC = n}

/-! ### Safe protocols -/

/-- A safe pure protocol (Definition 2.7): the input registers are kept unchanged and used only as
controls, so the protocol is given by input-controlled isometries on the workspaces (Alice's
controlled by `x`, Bob's and his final POVM by `y`) and an input-independent initial vector `θ` on
`A₀ ⊗ B₀`. -/
structure SafeProtocol (X Y O : Type) where
  A0 : Reg
  B0 : Reg
  θ : A0 × B0 → ℂ
  steps : Steps X Y O A0 B0

namespace SafeProtocol

variable {X Y O : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The pure protocol denoted by a safe protocol: input registers adjoined to the workspaces. -/
def toPure (P : SafeProtocol X Y O) : PureProtocol X Y O where
  A0 := P.A0
  B0 := P.B0
  θ := P.θ
  steps := P.steps.toPure (Reg.of (X × P.A0)) (Reg.of (Y × P.B0))
    (Equiv.refl _) (Equiv.refl _)

/-- Validity of a safe protocol. -/
def IsValid [Fintype O] (P : SafeProtocol X Y O) : Prop := IsUnitVec P.θ ∧ P.steps.IsValid

/-- Number of messages. -/
def numMessages (P : SafeProtocol X Y O) : ℕ := P.steps.numMessages

/-- `QIC(P, μ)` of the safe protocol (Definition 2.10 for `P.toPure`). -/
def QIC (P : SafeProtocol X Y O) (μ : X × Y → ℝ) : ℝ := P.toPure.QIC μ

/-- Worst-case error at most `ε` (of `P.toPure`; Bob produces the output). -/
def ComputesWithin [Fintype O] [DecidableEq O] (P : SafeProtocol X Y O) (f : X → Y → O) (ε : ℝ) :
    Prop :=
  P.toPure.ComputesWithin f ε

/-- The final pure workspace state `|ψ_xy⟩_{AB}` on input `(x, y)`, the safe input registers written
separately (Definition 2.8). -/
def finalState (P : SafeProtocol X Y O) (x : X) (y : Y) : P.steps.finA × P.steps.finB → ℂ :=
  P.steps.run x y P.θ

/-- The protocol potentials `V(ρ_0), …, V(ρ_m)` of Definition 3.6 under input distribution `μ` and
reference `α` on `T = R_X`. -/
def potentials (P : SafeProtocol X Y O) (α : Matrix X X ℂ) (μ : X × Y → ℝ) : List ℝ :=
  P.steps.potentials α μ (fun _ _ => P.θ)

/-- `V(ρ_i)` for `i = 0, …, m` (`0` past the end). -/
def potentialAt (P : SafeProtocol X Y O) (α : Matrix X X ℂ) (μ : X × Y → ℝ) (i : ℕ) : ℝ :=
  (P.potentials α μ).getD i 0

/-- `Σ_{i ∈ I_A} (V(ρ_i) − V(ρ_{i−1}))`, the sum of the potential increments over the messages
sent from Alice to Bob (messages are numbered `1, …, m`; message `i + 1` is the `i`-th entry of
`senders`). -/
def aliceIncrementSum (P : SafeProtocol X Y O) (α : Matrix X X ℂ) (μ : X × Y → ℝ) : ℝ :=
  ∑ i ∈ Finset.range P.numMessages,
    if P.steps.senders.getD i false then
      P.potentialAt α μ (i + 1) - P.potentialAt α μ i
    else 0

end SafeProtocol

end InfoPotentialQIC


