-- Prove2me | Definitions.hex_5b.hex_db.Def_QuantumUC_Network
-- name    : QuantumUC_Network
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:27.026597+00:00
-- url     : https://prove2.me/theorems/5bdbd475-42f1-57ac-b092-2f34567564ba
-- title:
--   Machines, networks, network execution $\mathrm{Exec}_N(k,z)$ and (perfect) indistinguishability
-- statement:
--   A **machine** (p. 11) is a sequence $E^{(k)}$ ($k\in\mathbb N$, the security parameter) of superoperators on $H_{state}\otimes H_{class}\otimes H_{quant}$; its identity is its position in a network. A **network** is a partial map from identities to machines.
--
--   **One step** $E_N^{(k)}$: measure $H_{class}$ and parse it as $(id_{sender},id_{rcpt},m)$; apply $E^{(k)}$ of the machine with identity $id_{rcpt}$ to its $H^{state}_{id_{rcpt}}\otimes H_{class}\otimes H_{quant}$; measure $H_{class}$ and parse it as $(id'_{sender},id'_{rcpt},m')$; if this fails or $id'_{sender}\ne id_{rcpt}$, initialize $H_{class}$ with $(\varepsilon,\texttt{environment},\varepsilon)$ and $H_{quant}$ with $\varepsilon$.
--
--   **Execution**: start with $(\varepsilon,\texttt{environment},z)$ in $H_{class}$ and $\varepsilon$ elsewhere; repeat: apply $E_N^{(k)}$, measure $H_{class}$, and on $(\texttt{environment},\varepsilon,out)$ return $out$. $\Pr[\mathrm{Exec}_N(k,z)=out]$ is the probability of returning $out$ (the loop may run forever, so this is a sub-distribution); `probOne` is $\Pr[\mathrm{Exec}_N(k,z)=1]$.
--
--   Two networks are **indistinguishable** if there is a negligible $\mu$ with $|\Pr[\mathrm{Exec}_N(k,z)=1]-\Pr[\mathrm{Exec}_M(k,z)=1]|\le\mu(k)$ for all $z,k$, **perfectly** if $\mu=0$ (p. 12).
--
--   **Formalization Note** The state of $H_N$ is indexed by (class, quant, local state of every identity); identities without a machine are never activated, their registers stay $\varepsilon$. A message that cannot be parsed, or that is addressed to an identity without machine, activates nobody; the post-step check then resets to $(\varepsilon,\texttt{environment},\varepsilon)$ (the paper leaves this case open). Probabilities are sums of nonnegative terms in $[0,\infty]$, so no real series is summed outside its domain.
-- source:
--   arXiv:0910.2912v1, Section 2, Machine model, Network execution, pp. 11-12

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic

set_option autoImplicit false

noncomputable section
open Classical
open scoped ENNReal

/-!
# Machines, networks, network execution and indistinguishability (Section 2, pp. 11-12)

Unruh, arXiv:0910.2912v1, Section 2 "Machine model", "Network execution", "Security model".

* A machine (p. 11) is an identity together with a sequence `E^{(k)}` of superoperators on
  `H_state ⊗ H_class ⊗ H_quant`. Here `MachineOp` is the sequence (a function of the security
  parameter `k`) and `IsMachine` says every `E^{(k)}` is a superoperator. The identity is the
  position of the machine in a network.
* A network (p. 11) is a set of machines with pairwise distinct identities; here a partial map
  `Network := Str → Option MachineOp` from identities to machines (distinctness is automatic).
* The state space `H_N = H_class ⊗ H_quant ⊗ ⨂_{id} H^{state}_{id}` is represented by basis labels
  `NIdx = Str × Str × (Str → Str)`: the class register, the quant register and the local state of
  every identity. Identities without a machine are never activated, so their registers stay `ε`
  and the dynamics are those of the paper's `H_N` (encoding).
* One step `E_N^{(k)}` (`stepOp`): measure `H_class` and parse it as `(id_sender, id_rcpt, m)`;
  apply `E_M^{(k)}` of the machine `M` with identity `id_rcpt` to `H^{state}_{id_rcpt} ⊗ H_class ⊗
  H_quant`; measure `H_class` and parse it as `(id'_sender, id'_rcpt, m')`; if this fails or
  `id'_sender ≠ id_rcpt`, initialize `H_class` with `(ε, environment, ε)` and `H_quant` with `ε`.
  Boundary convention (the paper leaves it open): an unparsable message, or a message to an
  identity without machine, activates nobody, and the check after the step then resets to
  `(ε, environment, ε)`.
* The execution (`execProb`): start in `(ε, environment, z)` in `H_class` and `ε` elsewhere;
  repeat: apply `E_N^{(k)}`, measure `H_class`; on `(environment, ε, out)` return `out`.
  `execProb N k z out` is the probability of terminating with output `out` (a sub-distribution: the
  loop need not terminate); `probOne N k z = Pr[Exec_N(k, z) = 1]`, with `1` the one-bit string.
* Indistinguishability (p. 12): `∃ μ` negligible, `∀ z k`, `|Pr[Exec_N(k,z)=1] − Pr[Exec_M(k,z)=1]|
  ≤ μ(k)`; perfect indistinguishability: `μ = 0`.
-/

namespace QuantumUC

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel IsDensity)

/-- The state transition operators `E^{(k)}` (`k ∈ ℕ`) of a machine (p. 11). -/
abbrev MachineOp := ℕ → Superop Idx3 Idx3

/-- Every `E^{(k)}` is a superoperator (p. 11). -/
def IsMachine (M : MachineOp) : Prop := ∀ k, IsSuperop (M k)

/-- A network: the machine with identity `id`, if any (p. 11). -/
abbrev Network := Str → Option MachineOp

/-- Every machine of the network is a machine (its `E^{(k)}` are superoperators). -/
def IsValidNet (N : Network) : Prop := ∀ (id : Str) (M : MachineOp), N id = some M → IsMachine M

/-- Basis labels of `H_N`: (class register, quant register, local state of every identity). -/
abbrev NIdx := Str × Str × (Str → Str)

/-- Apply the superoperator `Φ` of the machine with identity `id` to
`H^{state}_{id} ⊗ H_class ⊗ H_quant` (tensored with the identity on the other registers). -/
def applyAt (id : Str) (Φ : Superop Idx3 Idx3) : Superop NIdx NIdx :=
  fun X i j =>
    Φ (fun a b => X (a.2.1, a.2.2, Function.update i.2.2 id a.1)
                    (b.2.1, b.2.2, Function.update j.2.2 id b.1))
      (i.2.2 id, i.1, i.2.1) (j.2.2 id, j.1, j.2.1)

/-- The block of `X` in which `H_class` was measured with outcome `c`. -/
def projClass (c : Str) (X : Op NIdx) : Op NIdx :=
  fun i j => if i.1 = c ∧ j.1 = c then X i j else 0

/-- The reset content `(ε, environment, ε)` of `H_class`. -/
def resetMsg : Str := msg [] environment []

/-- The terminating content `(environment, ε, out)` of `H_class`. -/
def termMsg (out : Str) : Str := msg environment [] out

/-- The machine activated by the content `c` of `H_class`: the machine with identity `id_rcpt`
(the identity map if `c` cannot be parsed or no machine has identity `id_rcpt`). -/
def activate (N : Network) (k : ℕ) (c : Str) : Superop NIdx NIdx :=
  match parseMsg c with
  | some (_, r, _) =>
      match N r with
      | some M => applyAt r (M k)
      | none => id
  | none => id

/-- The outcome `c'` of the second measurement is accepted iff it parses as
`(id'_sender, id'_rcpt, m')` with `id'_sender = id_rcpt` of the incoming message `c`. -/
def accepted (c c' : Str) : Prop :=
  ∃ (r : Str) (rest : Str × Str × Str), parseMsg c = some rest ∧ rest.2.1 = r ∧
    ∃ (r' m' : Str), parseMsg c' = some (r, r', m')

/-- Second half of a step: measure `H_class`; keep an accepted outcome, otherwise initialize
`H_class` with `(ε, environment, ε)` and `H_quant` with `ε`. -/
def postStep (c : Str) (Y : Op NIdx) : Op NIdx :=
  fun i j =>
    (if i.1 = j.1 ∧ accepted c i.1 then Y i j else 0) +
    (if i.1 = resetMsg ∧ j.1 = resetMsg ∧ i.2.1 = [] ∧ j.2.1 = [] then
      ∑' c' : Str, (if accepted c c' then 0 else ∑' q : Str, Y (c', q, i.2.2) (c', q, j.2.2))
     else 0)

/-- One step `E_N^{(k)}` of the execution of `N` (p. 11). -/
def stepOp (N : Network) (k : ℕ) : Superop NIdx NIdx :=
  fun X i j => ∑' c : Str, postStep c (activate N k c (projClass c X)) i j

/-- The initial state: `(ε, environment, z)` in `H_class`, `ε` in all other registers. -/
def initState (z : Str) : Op NIdx :=
  fun i j => if i = (msg [] environment z, [], fun _ => []) ∧ j = i then 1 else 0

/-- `H_class` holds a terminating message `(environment, ε, out)`. -/
def IsTerminal (c : Str) : Prop := ∃ out : Str, c = termMsg out

/-- The (unnormalized) state at the start of the `t`-th loop iteration, on the event that the
execution has not terminated before. -/
def runState (N : Network) (k : ℕ) (z : Str) : ℕ → Op NIdx
  | 0 => initState z
  | t + 1 => fun i j =>
      if i.1 = j.1 ∧ ¬ IsTerminal i.1 then stepOp N k (runState N k z t) i j else 0

/-- The probability that the execution terminates in loop iteration `t` with output `out`. -/
def haltProb (N : Network) (k : ℕ) (z : Str) (t : ℕ) (out : Str) : ℝ≥0∞ :=
  ∑' p : Str × (Str → Str),
    ENNReal.ofReal (stepOp N k (runState N k z t) (termMsg out, p.1, p.2) (termMsg out, p.1, p.2)).re

/-- `Pr[Exec_N(k, z) = out]` (p. 11); the distribution may be a sub-distribution. -/
def execProb (N : Network) (k : ℕ) (z out : Str) : ℝ≥0∞ := ∑' t : ℕ, haltProb N k z t out

/-- `Pr[Exec_N(k, z) = 1]`. -/
def probOne (N : Network) (k : ℕ) (z : Str) : ℝ := (execProb N k z [true]).toReal

/-- p. 12: the networks `N` and `M` are indistinguishable. -/
def Indist (N M : Network) : Prop :=
  ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ (z : Str) (k : ℕ), |probOne N k z - probOne M k z| ≤ μ k

/-- p. 12: perfect indistinguishability (`μ = 0`). -/
def PerfIndist (N M : Network) : Prop := ∀ (z : Str) (k : ℕ), probOne N k z = probOne M k z

end QuantumUC


