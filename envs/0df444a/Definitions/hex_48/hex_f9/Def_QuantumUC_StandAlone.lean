-- Prove2me | Definitions.hex_48.hex_f9.Def_QuantumUC_StandAlone
-- name    : QuantumUC_StandAlone
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:37.876904+00:00
-- url     : https://prove2.me/theorems/48f9ce67-0f00-5ce7-b43e-3a714a9fa37f
-- title:
--   The statistical quantum stand-alone model for corrupted Bob with a black-box simulator; conditions on Alice (Section 4, Theorem 20)
-- statement:
--   "$\pi$ implements $F$ in the statistical quantum stand-alone model for corrupted Bob if for any adversary Adv there is a simulator Sim such that for any quantum state $\rho_{adv}$ the trace distance between $\rho_{real}$ and $\rho_{ideal}$ is negligible" (p. 21), with Theorem 20's simulator conditions (QPT, black box, no rewinding, outputs the adversary's output).
--
--   `StandaloneSecureBobBB π F Sim*`: for every adversary `Adv` and every family of states $\rho_{adv}$ there is a negligible $\mu$ such that for every two-outcome measurement $\{E,1-E\}$ of the joint output (Alice's output, the adversary's output) and every $k$, the outcome probabilities in the real and ideal stand-alone executions differ by at most $\mu(k)$. Real: $\{$Alice, $B^C$, Adv, $J\}$. Ideal: $\{\tilde A,B^C,F,$ Sim* at `adversary`, Adv moved to the internal identity `advInt`, $J\}$: `Sim*` exchanges messages with `Adv` only (black box, no rewinding), all of `Adv`'s messages except its output go to `Sim*`, and `Adv`'s output goes out directly. The judge $J$ gives $\rho_{adv}$ to the adversary side, records Alice's output, re-activates the adversary side after every other event, and measures the joint output when the adversary outputs.
--
--   `NoInput A`: Alice's reaction to a message from the environment does not depend on its content. `SilentAfterOutput A`: there is a set $D$ of states entered whenever Alice sends her output to the environment, in which she ignores every message.
--
--   **Formalization Note** The trace distance of the joint outputs is the supremum over two-outcome measurements, so it is negligible iff one negligible $\mu$ bounds all measured differences.
-- source:
--   arXiv:0910.2912v1, Section 4, p. 21

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_83.hex_a5.Def_QuantumUC_Complexity
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities

set_option autoImplicit false

noncomputable section
open Classical

/-!
# The statistical quantum stand-alone model for corrupted Bob (Section 4, p. 21)

Unruh, arXiv:0910.2912v1, Section 4: "we say that the protocol `π` implements `F` in the statistical
quantum stand-alone model for corrupted Bob if the following holds: For any adversary `Adv`, there is
a simulator `Sim` such that for any quantum state `ρ_adv`, the trace distance between the states
`ρ_real` and `ρ_ideal` is negligible. Here, the state `ρ_real` is defined to be the joint state
consisting of the output of Alice and of the adversary after a protocol execution in which the
adversary gets `ρ_adv` as his initial input. The state `ρ_ideal` is defined to be the joint state
consisting of the output of Alice and of the simulator after an execution in which the simulator
first gets `ρ_adv` as his initial input, then may give arbitrary inputs to `F` in the name of Bob,
then gets the outputs for Bob from `F`, and then produces his output." Theorem 20 adds: the
simulator is quantum-polynomial-time, simulates the adversary as a black box (its description does
not otherwise depend on the adversary), does not rewind it, and outputs the adversary's output.

Encoding (reading):
* The executions are networks of the model: real = `{Alice, B^C, Adv, J}`, ideal =
  `{Ã, B^C, F, Sim*, Adv', J}`, where `B^C` is Bob's corruption party (so the adversary/simulator
  acts in Bob's name), `Ã` the dummy party delivering `F`'s output to Alice's output.
* **Black box, no rewinding, output of the adversary**: the simulator is a fixed machine `Sim*`
  (independent of `Adv`) at identity `adversary`; the adversary runs as a separate machine `Adv'`
  (`Adv` moved to the identity `advInt`), so `Sim*` only exchanges messages with it (black box, no
  access to its state, hence no rewinding), all of `Adv`'s messages except its output go to `Sim*`,
  and `Adv`'s output goes directly out (the simulator's output is that of `Adv`).
* **Joint output and trace distance**: the stand-alone judge `J` (at `environment`) gives `ρ_adv` to
  the adversary side first, records Alice's output (classical), reactivates the adversary side after
  every other event, and when the adversary outputs `(class part, quant part)`, measures the joint
  output with a two-outcome measurement `{E, 1 − E}` (`E` depending on Alice's output and the class
  part). The trace distance is the supremum over these measurements, so "the trace distance is
  negligible" is "`∃ μ` negligible such that for every measurement family `E` and every `k`,
  `|Pr_real[1] − Pr_ideal[1]| ≤ μ(k)`".
-/

namespace QuantumUC

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel IsDensity)

/-- The internal identity of the black-box adversary inside the simulation. -/
def advInt : Str := kw 16

/-- The adversary `M` moved to identity `advInt`: it receives what `Sim*` (identity `adversary`)
sends it, its messages go to `Sim*` (wrapped with their intended recipient), except its output to
`environment`, which goes out directly. -/
def relocate (M : MachineOp) : MachineOp := fun k ρ =>
  classRewrite (fun y =>
      match parseMsg y with
      | some (s, r, m) =>
          if s = adversary then
            (if r = environment then msg advInt environment m else msg advInt adversary (msg adversary r m))
          else []
      | none => [])
    (M k (classRewrite (fun x => match parseMsg x with
                                  | some (_, _, payload) => payload
                                  | none => [])
      (keepClass {x | ∃ m, parseMsg x = some (adversary, advInt, m)} ρ)))
  + classRewrite (fun _ => []) (keepClass {x | ¬ ∃ m, parseMsg x = some (adversary, advInt, m)} ρ)

/-- `0 ≤ E ≤ 1` (all finite quadratic forms of `E` and of `1 − E` are real and nonnegative). -/
def IsEffect (E : Op Str) : Prop :=
  ∀ (s : Finset Str) (z : Str → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).re ∧
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * ((if i = j then 1 else 0) - E i j) * z j).re ≥ 0

/-- The diagonal block of `X` with state label `s` and class label `c`, as an operator on
`H_quant`. -/
def quantBlock (X : Op Idx3) (s c : Str) : Op Str := fun q q' => X (s, c, q) (s, c, q')

/-- `tr(E Q)`. -/
def traceMul (E Q : Op Str) : ℂ := ∑' q : Str, ∑' q' : Str, E q q' * Q q' q

/-- The trace of `Q`. -/
def traceOp (Q : Op Str) : ℂ := ∑' q : Str, Q q q

/-- What the judge does on the classical contents `(s, c)` of its state and class registers. -/
inductive JudgeAct
  /-- Write state `s₁`, class `c₁`, and the state `ρ` into `H_quant`. -/
  | prep (s₁ c₁ : Str)
  /-- Measure `H_quant` with `{E, 1 − E}` and terminate with the outcome bit. -/
  | measure (E : Op Str)
  /-- Write state `s₁`, class `c₁`, `ε` into `H_quant`. -/
  | cont (s₁ c₁ : Str)

/-- The judge's action. State `ε` (start), `1·tup []` (running, no output of Alice yet),
`1·tup [a]` (Alice's output `a` recorded). -/
def judgeAct (outId : Str) (E : Option Str → Str → Op Str) (s c : Str) : JudgeAct :=
  if s = [] then JudgeAct.prep (encState []) (msg environment adversary [])
  else
    let rec_ : Option Str := match decState s with
      | [a] => some a
      | _ => none
    match parseMsg c with
    | some (snd, _, out) =>
        if snd = alice ∧ rec_ = none then JudgeAct.cont (encState [out]) (msg environment adversary [])
        else if snd = outId then JudgeAct.measure (E rec_ out)
        else JudgeAct.cont s (msg environment adversary [])
    | none => JudgeAct.cont s (msg environment adversary [])

/-- **The stand-alone judge** `J(ρ_adv, E)` with the adversary's output expected from `outId`. -/
def judgeOp (outId : Str) (ρadv : ℕ → Op Str) (E : ℕ → Option Str → Str → Op Str) : MachineOp :=
  fun k X x y => ∑' s : Str, ∑' c : Str,
    match judgeAct outId (E k) s c with
    | JudgeAct.prep s₁ c₁ =>
        if x.1 = s₁ ∧ y.1 = s₁ ∧ x.2.1 = c₁ ∧ y.2.1 = c₁ then
          traceOp (quantBlock X s c) * ρadv k x.2.2 y.2.2 else 0
    | JudgeAct.measure Ef =>
        if x.1 = s ∧ y.1 = s ∧ x.2.2 = [] ∧ y.2.2 = [] then
          (if x.2.1 = termMsg [true] ∧ y.2.1 = termMsg [true] then traceMul Ef (quantBlock X s c)
           else if x.2.1 = termMsg [false] ∧ y.2.1 = termMsg [false] then
             traceOp (quantBlock X s c) - traceMul Ef (quantBlock X s c)
           else 0)
        else 0
    | JudgeAct.cont s₁ c₁ =>
        if x.1 = s₁ ∧ y.1 = s₁ ∧ x.2.1 = c₁ ∧ y.2.1 = c₁ ∧ x.2.2 = [] ∧ y.2.2 = [] then
          traceOp (quantBlock X s c) else 0

/-- The two-party protocol with Alice's machine `A` and Bob's machine `B` (no ideal
functionality). -/
def twoParty (A B : MachineOp) : Protocol where
  mach := fun id => if id = alice then some A else if id = bob then some B else none
  parties := {alice, bob}

/-- The real stand-alone network for corrupted Bob: `{Alice, B^C, Adv, J}`. -/
def standaloneReal (π : Protocol) (Adv J : MachineOp) : Network := execNet π {bob} Adv J

/-- The ideal stand-alone network for corrupted Bob with the black-box simulator `Sim*` and the
adversary `Adv` inside: `{Ã, B^C, F, Sim*, Adv', J}`. -/
def standaloneIdeal (π : Protocol) (F : Functionality) (SimStar Adv J : MachineOp) : Network :=
  fun id => if id = advInt then some (relocate Adv)
    else execNet (idealProto π F {bob}) {bob} SimStar J id

/-- **`π` implements `F` in the statistical quantum stand-alone model for corrupted Bob, with the
black-box simulator `Sim*`** (Section 4 and Theorem 20, p. 21; see the module doc). For every
adversary and every initial state `ρ_adv` there is a negligible `μ` bounding, for every
two-outcome measurement of the joint output, the difference of the outcome probabilities. -/
def StandaloneSecureBobBB (π : Protocol) (F : Functionality) (SimStar : MachineOp) : Prop :=
  ∀ Adv : MachineOp, IsMachine Adv →
    ∀ ρadv : ℕ → Op Str, (∀ k, IsDensity (ρadv k)) →
      ∃ μ : ℕ → ℝ, Negligible μ ∧
        ∀ E : ℕ → Option Str → Str → Op Str, (∀ k a o, IsEffect (E k a o)) → ∀ k : ℕ,
          |probOne (standaloneReal π Adv (judgeOp adversary ρadv E)) k [] -
            probOne (standaloneIdeal π F SimStar Adv (judgeOp advInt ρadv E)) k []| ≤ μ k

/-! ### Conditions on Alice in Theorem 20 -/

/-- The operator equal to `σ` (on `H_state ⊗ H_quant`) with `H_class` holding `c`. -/
def embedClass (c : Str) (σ : Op (Str × Str)) : Op Idx3 :=
  fun x y => if x.2.1 = c ∧ y.2.1 = c then σ (x.1, x.2.2) (y.1, y.2.2) else 0

/-- "Alice takes no input": her reaction to a message from the environment does not depend on its
content. -/
def NoInput (A : MachineOp) : Prop :=
  ∀ (k : ℕ) (m m' : Str) (σ : Op (Str × Str)), IsDensity σ →
    A k (embedClass (msg environment alice m) σ) = A k (embedClass (msg environment alice m') σ)

/-- Ignore the incoming message: keep the state, `H_class := ε`, `H_quant := ε`. -/
def ignoreOp : Superop Idx3 Idx3 := fun ρ x y =>
  if x.2.1 = [] ∧ y.2.1 = [] ∧ x.2.2 = [] ∧ y.2.2 = [] then
    ∑' c : Str, ∑' q : Str, ρ (x.1, c, q) (y.1, c, q) else 0

/-- "Alice does not accept messages after sending her output": there is a set `D` of states such
that whenever Alice sends a message to the environment (her output) her new state is in `D`, and in
a state of `D` she ignores every message. -/
def SilentAfterOutput (A : MachineOp) : Prop :=
  ∃ D : Set Str,
    (∀ (k : ℕ) (ρ : Op Idx3), IsDensity ρ → ∀ x : Idx3, A k ρ x x ≠ 0 →
        (∃ out : Str, x.2.1 = msg alice environment out) → x.1 ∈ D) ∧
    (∀ (k : ℕ) (ρ : Op Idx3), IsDensity ρ → (∀ x y : Idx3, ρ x y ≠ 0 → x.1 ∈ D ∧ y.1 ∈ D) →
        A k ρ = ignoreOp ρ)

end QuantumUC


