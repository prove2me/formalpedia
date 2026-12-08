-- Prove2me | Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw
-- name    : QMACollapse_Claw
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:17.931069+00:00
-- url     : https://prove2.me/theorems/e68d28a1-4089-5367-b29a-21b952a4c2a9
-- title:
--   Claw states, the claw-state generation protocol of §3.1, the states ζ, and the glued protocol of §5
-- statement:
--   Fixed security parameter $\lambda$, $\tau=\log T$ ($T=2^\tau$, $t\in\{0,1\}^\tau$), string length $n$, keyed function $f_k:\{0,1\}^\tau\to\{0,1\}^{2n}$ with $f_k(t)=(y_{t,0},y_{t,1})$.
--
--   1. **Claw states (§2.2).** $|\psi_{x_0,x_1}\rangle=(|0,x_0\rangle+|1,x_1\rangle)/\sqrt2$, $\rho_{x_0,x_1}$ its density matrix.
--   2. **The protocol of §3.1.** Client randomness $X=(k,\{x_{i,b}\},\{k_{i,b}\})$; table $c_{t,i}=f_k(t)\oplus f_{k_{i,1-t_i}}(t)$; quantum message $T^{-1/2}\sum_t(\otimes_i|t_i,x_{i,t_i},k_{i,t_i}\rangle)|\psi_{y_{t,0},y_{t,1}}\rangle$; the server's message $d=(d_i)$, $d_i=(d^{(0)}_i,d^{(1)}_i,d^{(2)}_i)$; the check $\mathrm{Valid}_X(d)$: for all $i$, $d^{(1)}_i\ne0$ and $\langle d_i,(1,x_{i,0}\oplus x_{i,1},k_{i,0}\oplus k_{i,1})\rangle=0$. The honest server's first registers after step (iv) are $\otimes_i(|0,x_{i,0},k_{i,0}\rangle+|1,x_{i,1},k_{i,1}\rangle)/\sqrt2$, measured in the Hadamard basis.
--   3. **Servers.** A malicious server is a sequence of stages on its qubits (the client's quantum message registers, then a workspace in an arbitrary pure state $|\alpha\rangle$): each stage receives the client's classical message by $X$ gates, applies a circuit, and measures wires to form its reply. The winning probability of a client predicate is computed branch by branch. A QPT server family has polynomial size and unit $|\alpha\rangle$.
--   4. **Theorem 3.1's experiment.** Stage 1 receives the table (the quantum message is present from the start) and outputs $d$; the client samples $t^*$ and sends $t^*,\{y_{t,0},y_{t,1}\}_{t\ne t^*}$; the server wins iff its reply is $(y_{t^*,0},y_{t^*,1})$ and $\mathrm{Valid}_X(d)$.
--   5. **The proof's notation.** $\Pi_X=\sum_{d:\mathrm{Valid}_X(d)}|d\rangle\langle d|_D\otimes I$; $|\zeta_{X,t}\rangle=\Pi_XA(\otimes_i|t_i,x_{i,t_i},k_{i,t_i}\rangle|\psi_{y_{t,0},y_{t,1}}\rangle|\alpha\rangle)$ for a first stage $A$ depending on the table; the second-stage POVM $M_{t,y_0,y_1}=(U_2X^{L_t})^\dagger\Pi_{(y_0,y_1)}(U_2X^{L_t})$ with the client's final message $L_t=(t,\{y_{u,0},y_{u,1}\}_{u\ne t})$.
--   6. **The glued protocol of §5.** $L$ sequential copies of §3.1, uniform permutations $\pi_i$ of $\{0,1\}^\tau$, the gluing bits $e_{i,t}$ ($e_{1,t}=0$) and $Y_{t,b}$ of Eq. (8); a glued server receives copy $i$'s quantum message in copy $i$ (its earlier stages do not touch it); Lemma 5.3's experiment gives $\{Y_{t,0},Y_{t,1}\}_{t\ne t^*}$ after the client's output and asks for $(Y_{t^*,0},Y_{t^*,1})$, winning iff no copy's check fails and the answer is correct. The honest abort probability is one minus the probability that every copy passes.
--   7. **Gluing (§5, step (iii)).** For each $t$, CNOTs from the leading qubit of claw $1$ to the leading qubit of each other claw, then measurement of those leading qubits with outcomes $e_{i,t}$ and discarding them; the glued claws $\otimes_t|\psi_{Y_{t,0},Y_{t,1}}\rangle$.
--
--   **Formalization Note** The isometry $V_t$ of the paper is omitted from $\zeta$ (it preserves norms) and folded into $M$. The server's auxiliary input is pure, as in the proof of Theorem 3.1 (p. 11: mixed advice is purified). Lists of strings are concatenated in a fixed order of $\{0,1\}^\tau$.
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §2.2, pp. 8–9; §3.1, pp. 10–11; proof of Theorem 3.1, pp. 11–12; §5 steps (i)–(iv) and Eq. (8), pp. 18–19

import Mathlib
import Definitions.hex_d7.hex_d2.Def_QMACollapse_Crypto

set_option autoImplicit false

/-!
# Claw states, the claw-state generation protocol (§3.1), and the glued protocol (§5)

Bartusek–Malavolta, arXiv:2609.35633v1, §2.2 (pp. 8–9), §3.1 (pp. 10–11), the notation of the
proof of Theorem 3.1 (pp. 11–12), and §5 steps (i)–(iv) with Eq. (8) (pp. 18–19).

Fixed security parameter `lam`, `τ = log T` (so `T = 2^τ` and `t ∈ {0,1}^τ`), string length `n`
(`n = λ` in §3.1), and a keyed function `fk : {0,1}^λ → {0,1}^τ → {0,1}^{2n}`; `f_k(t)` is the
pair `(y_{t,0}, y_{t,1})` (first and second half).

**Servers.** A malicious server interacting with a client that sends classical messages and pure
quantum states is a `StageServer`: its qubits are the client's quantum message registers
(wires `0 … cLen-1`, holding the client's states) followed by `w` workspace qubits in an arbitrary
pure state `|α⟩` (the paper's pure auxiliary input; mixed advice is purified, §3.2). In stage `j`
it receives the client's classical message by `X` gates on its wires `inW`, applies a circuit,
and measures its wires `outW`, the outcome being its classical message to the client.
-/

noncomputable section

namespace QMACollapse

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str)

/-! ### Claw states (§2.2) -/

/-- The claw state `|ψ_{x₀,x₁}⟩ = (|0, x₀⟩ + |1, x₁⟩)/√2` on `1 + n` qubits (wire `0` is the
leading qubit). -/
def clawKet {n : ℕ} (x0 x1 : Basis n) : Ket (1 + n) :=
  WithLp.toLp 2 fun y =>
    if sndPart y = (if fstPart y 0 then x1 else x0) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- `ρ_{x₀,x₁} = |ψ_{x₀,x₁}⟩⟨ψ_{x₀,x₁}|`. -/
def clawDM {n : ℕ} (x0 x1 : Basis n) : Matrix (Basis (1 + n)) (Basis (1 + n)) ℂ :=
  pureDM (clawKet x0 x1)

/-! ### The client's randomness and messages (§3.1, steps (i)–(iii)) -/

/-- The client's random choices `X = (k, {x_{i,b}}, {k_{i,b}})`, `i ∈ [log T]`, `b ∈ {0,1}`. -/
abbrev ClawRand (lam τ n : ℕ) := Basis lam × (Fin τ → Bool → Basis n) × (Fin τ → Bool → Basis lam)

/-- The length `1 + n + λ` of one block `(b, x, k)`. -/
abbrev blockLen (lam n : ℕ) : ℕ := 1 + n + lam

/-- The length of the client's quantum message: `log T` blocks and one claw. -/
abbrev msgLen (lam τ n : ℕ) : ℕ := τ * blockLen lam n + (1 + n)

/-- The block `|b, x, k⟩` as a basis state. -/
def blockState {lam n : ℕ} (b : Bool) (x : Basis n) (k : Basis lam) : Basis (blockLen lam n) :=
  Fin.append (Fin.append (fun _ : Fin 1 => b) x) k

/-- `y_{t,0}`: the first half of `f_k(t)`. -/
def yZero {n : ℕ} (v : Basis (n + n)) : Basis n := fstPart v

/-- `y_{t,1}`: the second half of `f_k(t)`. -/
def yOne {n : ℕ} (v : Basis (n + n)) : Basis n := sndPart v

/-- The client's classical table (step (ii)), `c_{t,i} = f_k(t) ⊕ f_{k_{i,1−t_i}}(t)`, listed over
`t` (in the fixed order of `{0,1}^τ`) and then `i`. -/
def clawTable {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n)) (X : ClawRand lam τ n) :
    Str :=
  (domainList τ).flatMap fun t => (List.finRange τ).flatMap fun i =>
    toBits (bxor (fk X.1 t) (fk (X.2.2 i (!t i)) t))

/-- The branch `(⊗_i |t_i, x_{i,t_i}, k_{i,t_i}⟩) ⊗ |ψ_{y_{t,0}, y_{t,1}}⟩` of the client's message. -/
def clawBranch {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n)) (X : ClawRand lam τ n)
    (t : Basis τ) : Ket (msgLen lam τ n) :=
  tensorKet (ketB (ofBlocks fun i => blockState (t i) (X.2.1 i (t i)) (X.2.2 i (t i))))
    (clawKet (yZero (fk X.1 t)) (yOne (fk X.1 t)))

/-- The client's quantum message (step (iii)):
`T^{-1/2} Σ_t (⊗_i |t_i, x_{i,t_i}, k_{i,t_i}⟩) ⊗ |ψ_{y_{t,0},y_{t,1}}⟩`. -/
def clawMessage {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n)) (X : ClawRand lam τ n) :
    Ket (msgLen lam τ n) :=
  ((Real.sqrt ((2 : ℝ) ^ τ) : ℝ) : ℂ)⁻¹ • ∑ t : Basis τ, clawBranch fk X t

/-- The parts `(d⁽⁰⁾_i, d⁽¹⁾_i, d⁽²⁾_i)` of block `i` of the server's message `d`. -/
def dParts {lam τ n : ℕ} (d : Basis (τ * blockLen lam n)) (i : Fin τ) :
    Bool × Basis n × Basis lam :=
  (fstPart (fstPart (blockOf d i)) 0, sndPart (fstPart (blockOf d i)), sndPart (blockOf d i))

/-- The client's check (step (vi)): for every `i`, `d⁽¹⁾_i ≠ 0` and
`⟨d_i, (1, x_{i,0} ⊕ x_{i,1}, k_{i,0} ⊕ k_{i,1})⟩ = 0`. -/
def ClawValid {lam τ n : ℕ} (X : ClawRand lam τ n) (d : Basis (τ * blockLen lam n)) : Prop :=
  ∀ i : Fin τ, (dParts d i).2.1 ≠ zeroBasis n ∧
    xor (dParts d i).1 (xor (dotF2 (dParts d i).2.1 (bxor (X.2.1 i false) (X.2.1 i true)))
      (dotF2 (dParts d i).2.2 (bxor (X.2.2 i false) (X.2.2 i true)))) = false

instance {lam τ n : ℕ} (X : ClawRand lam τ n) (d : Basis (τ * blockLen lam n)) :
    Decidable (ClawValid X d) := by
  unfold ClawValid; infer_instance

/-- The nonzero checks `∀ i, d⁽¹⁾_i ≠ 0`. -/
def NonzeroChecks {lam τ n : ℕ} (d : Basis (τ * blockLen lam n)) : Prop :=
  ∀ i : Fin τ, (dParts d i).2.1 ≠ zeroBasis n

instance {lam τ n : ℕ} (d : Basis (τ * blockLen lam n)) : Decidable (NonzeroChecks (lam := lam) d) := by
  unfold NonzeroChecks; infer_instance

/-- The client randomness with the strings `x_{i,1−t_i}` replaced by `z i`. -/
def replaceHidden {lam τ n : ℕ} (X : ClawRand lam τ n) (t : Basis τ) (z : Fin τ → Basis n) :
    ClawRand lam τ n :=
  (X.1, fun i b => if b = t i then X.2.1 i b else z i, X.2.2)

/-! ### The honest server (§3.1, steps (iv)–(v)) -/

/-- The honest server's first registers after step (iv):
`T^{-1/2} Σ_t ⊗_i |t_i, x_{i,t_i}, k_{i,t_i}⟩ = ⊗_i (|0, x_{i,0}, k_{i,0}⟩ + |1, x_{i,1}, k_{i,1}⟩)/√2`;
after step (iv) they are in tensor product with the claws `⊗_t |ψ_{y_{t,0}, y_{t,1}}⟩`. -/
def honestFirst {lam τ n : ℕ} (X : ClawRand lam τ n) : Ket (τ * blockLen lam n) :=
  WithLp.toLp 2 fun z => ∏ i : Fin τ,
    ((if blockOf z i = blockState false (X.2.1 i false) (X.2.2 i false) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) +
      (if blockOf z i = blockState true (X.2.1 i true) (X.2.2 i true) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0))

/-- The probability of outcome `d` when the `N` qubits in state `φ` are measured in the Hadamard
basis: `|⟨d| H^{⊗N} |φ⟩|²`, `⟨d|H^{⊗N}|z⟩ = 2^{-N/2} (-1)^{⟨d, z⟩}`. -/
def hadamardProb {N : ℕ} (φ : Ket N) (d : Basis N) : ℝ :=
  ‖∑ z : Basis N, (if dotF2 d z then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ N * φ z‖ ^ 2

/-- The probability that the honest server passes the client's checks (step (v)–(vi)). -/
def honestPassProb {lam τ n : ℕ} (X : ClawRand lam τ n) : ℝ :=
  ∑ d : Basis (τ * blockLen lam n), if ClawValid X d then hadamardProb (honestFirst X) d else 0

/-! ### Servers that receive classical messages and quantum states -/

/-- One stage of a server on `N` qubits. -/
structure Stage (N : ℕ) where
  /-- Wires receiving the client's classical message. -/
  inW : List (Fin N)
  /-- The circuit. -/
  circ : Circ N
  /-- Wires measured to form the server's message. -/
  outW : List (Fin N)

/-- The operator of a stage on incoming message `c` and outgoing message `o`. -/
def Stage.op {N : ℕ} (s : Stage N) (c o : Str) : Matrix (Basis N) (Basis N) ℂ :=
  outcomeProj s.outW o * circuitMatrix s.circ * loadX s.inW c

/-- Size of a stage. -/
def Stage.size {N : ℕ} (s : Stage N) : ℕ := s.inW.length + s.circ.length + s.outW.length

/-- The stage touches no wire satisfying `F`. -/
def Stage.Avoids {N : ℕ} (s : Stage N) (F : Fin N → Prop) : Prop :=
  (∀ v ∈ s.inW, ¬ F v) ∧ (∀ v ∈ s.outW, ¬ F v) ∧ ∀ g ∈ s.circ, ∀ a, ¬ F (g.targets a)

/-- A server with `k` stages whose first `cLen` qubits hold the client's quantum messages and whose
`w` workspace qubits start in the pure state `alpha`. -/
structure StageServer (cLen k : ℕ) where
  /-- Workspace qubits. -/
  w : ℕ
  /-- Initial workspace state (auxiliary input). -/
  alpha : Ket w
  /-- The stages. -/
  stages : Fin k → Stage (cLen + w)

/-- Size of a stage server. -/
def StageServer.size {cLen k : ℕ} (S : StageServer cLen k) : ℕ :=
  S.w + ∑ j, (S.stages j).size

/-- A non-uniform QPT stage server: unit auxiliary state, polynomial size. -/
def IsQPTStageServer {cLen k : ℕ → ℕ} (S : (lam : ℕ) → StageServer (cLen lam) (k lam)) : Prop :=
  (∀ lam, ‖(S lam).alpha‖ = 1) ∧ PolyBound fun lam => (S lam).size

/-- The winning probability from stage `j` on, with message history `hist` (the server's outcomes
so far) and current subnormalized state `v`; `msg hist` is the client's next classical message and
`win` decides the final history. -/
def StageServer.winFrom {cLen k : ℕ} (S : StageServer cLen k) (msg : List Str → Str)
    (win : List Str → Bool) : ℕ → List Str → Ket (cLen + S.w) → ℝ
  | j, hist, v =>
    if h : j < k then
      ∑ o : Basis (S.stages ⟨j, h⟩).outW.length,
        S.winFrom msg win (j + 1) (hist ++ [toBits o])
          (act ((S.stages ⟨j, h⟩).op (msg hist) (toBits o)) v)
    else if win hist then ‖v‖ ^ 2 else 0
  termination_by j => k - j

/-- The probability that the client's predicate `win` holds when the client's quantum messages are
`ψ` and its classical messages are given by `msg`. -/
def StageServer.winProb {cLen k : ℕ} (S : StageServer cLen k) (ψ : Ket cLen)
    (msg : List Str → Str) (win : List Str → Bool) : ℝ :=
  S.winFrom msg win 0 [] (tensorKet ψ S.alpha)

/-! ### The experiment of Theorem 3.1 -/

/-- The strings `{y_{u,0}, y_{u,1}}_{u ≠ t*}` (concatenated in the fixed order). -/
def othersStr {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n)) (k : Basis lam)
    (ts : Basis τ) : Str :=
  ((domainList τ).filter (· ≠ ts)).flatMap fun u => toBits (fk k u)

/-- The success probability in the experiment of Theorem 3.1: the client runs §3.1 (classical table
in stage 1, quantum message from the start); after the server sends `d` it samples
`t* ∈ {0,1}^τ` and sends `t*` and `{y_{t,0}, y_{t,1}}_{t≠t*}`; the server wins if its reply is
`(y_{t*,0}, y_{t*,1})` and `d` passes the checks. -/
def weakClawSucc {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n))
    (S : StageServer (msgLen lam τ n) 2) : ℝ :=
  avg fun Xt : ClawRand lam τ n × Basis τ =>
    S.winProb (clawMessage fk Xt.1)
      (fun hist => if hist = [] then clawTable fk Xt.1 else toBits Xt.2 ++ othersStr fk Xt.1.1 Xt.2)
      (fun hist => decide (ClawValid Xt.1 (ofBits _ (hist.getD 0 [])) ∧
        hist.getD 1 [] = toBits (fk Xt.1.1 Xt.2)))

/-! ### The states `ζ_{X,t}` (proof of Theorem 3.1) -/

/-- `Π_X = Σ_{d : Valid_X(d)} |d⟩⟨d|_D ⊗ I`, `D` the wires `dW` (read as the blocks of `d`). -/
def validProj {lam τ n N : ℕ} (X : ClawRand lam τ n) (dW : List (Fin N)) :
    Matrix (Basis N) (Basis N) ℂ :=
  ∑ o : Basis dW.length, if ClawValid X (ofBits _ (toBits o)) then outcomeProj dW (toBits o) else 0

/-- `|ζ_{X,t}⟩ = Π_X A (⊗_i |t_i, x_{i,t_i}, k_{i,t_i}⟩ |ψ_{y_{t,0},y_{t,1}}⟩ |α⟩)` for a first
stage `A` (an operator depending on the classical table) whose output `d` lies on the wires `dW`.
The isometry `V_t` of the paper is omitted: it preserves norms and is absorbed into the second
stage's measurement (`secondStagePOVM`). -/
def zeta {lam τ n w : ℕ} (fk : Basis lam → Basis τ → Basis (n + n))
    (A : Str → Matrix (Basis (msgLen lam τ n + w)) (Basis (msgLen lam τ n + w)) ℂ)
    (dW : List (Fin (msgLen lam τ n + w))) (alpha : Ket w) (X : ClawRand lam τ n) (t : Basis τ) :
    Ket (msgLen lam τ n + w) :=
  act (validProj X dW) (act (A (clawTable fk X)) (tensorKet (clawBranch fk X t) alpha))

/-- The first stage `A = U₁ X^{table}` of a two-stage server. -/
def firstStageOp {lam τ n : ℕ} (S : StageServer (msgLen lam τ n) 2) (c : Str) :
    Matrix (Basis (msgLen lam τ n + S.w)) (Basis (msgLen lam τ n + S.w)) ℂ :=
  circuitMatrix (S.stages 0).circ * loadX (S.stages 0).inW c

/-- The POVM element `M_{t, y₀, y₁}` of the second stage, with the client's final message
`L = (t, {y_{u,0}, y_{u,1}}_{u ≠ t})` loaded: `(U₂ X^L)† Π_{(y₀,y₁)} (U₂ X^L)`. -/
def secondStagePOVM {lam τ n : ℕ} (fk : Basis lam → Basis τ → Basis (n + n))
    (S : StageServer (msgLen lam τ n) 2) (k : Basis lam) (t : Basis τ) (y : Basis (n + n)) :
    Matrix (Basis (msgLen lam τ n + S.w)) (Basis (msgLen lam τ n + S.w)) ℂ :=
  let U := circuitMatrix (S.stages 1).circ * loadX (S.stages 1).inW (toBits t ++ othersStr fk k t)
  Uᴴ * outcomeProj (S.stages 1).outW (toBits y) * U

/-! ### The glued protocol (§5, steps (i)–(iv), Eq. (8)) -/

/-- The bits `e_{i,t}` read from the server's gluing message (`e_{1,t} = 0`; for `i ≥ 2` the
entries are listed by `i`, then by `t` in the fixed order). Copies are indexed from `0`. -/
def gluingBit {τ : ℕ} (e : Str) (i : ℕ) (t : Basis τ) : Bool :=
  if i = 0 then false else e.getD ((i - 1) * 2 ^ τ + (domainList τ).idxOf t) false

/-- `Y_{t,b}` of Eq. (8): block `i` is `y^{(i)}_{π_i(t), b ⊕ e_{i,t}}` (as a string). -/
def gluedY {lam τ n L : ℕ} (fk : Basis lam → Basis τ → Basis (n + n)) (X : Fin L → ClawRand lam τ n)
    (π : Fin L → Equiv.Perm (Basis τ)) (e : Str) (t : Basis τ) (b : Bool) : Str :=
  (List.finRange L).flatMap fun i =>
    let v := fk (X i).1 (π i t)
    toBits (if xor b (gluingBit e i.val t) then yOne v else yZero v)

/-- The permutations `π_1, …, π_L`, each listed as `π_i(t)` over `t` in the fixed order. -/
def permsStr {τ L : ℕ} (π : Fin L → Equiv.Perm (Basis τ)) : Str :=
  (List.finRange L).flatMap fun i => (domainList τ).flatMap fun t => toBits (π i t)

/-- Wire `v` of a glued server lies in the quantum message register of a copy after copy `j`. -/
def LaterCopyWire {cLen L w : ℕ} (j : ℕ) (v : Fin (L * cLen + w)) : Prop :=
  ∃ h : v.val < L * cLen, j < (finProdFinEquiv.symm (⟨v.val, h⟩ : Fin (L * cLen))).1.val

/-- A server of the glued protocol with `L` copies: stages `0, …, L-1` are the `L` sequential
copies of §3.1 (classical table in, `d` out), stage `L` receives the permutations and sends the
gluing bits, stage `L + 1` receives the leakage and sends its guess. The quantum message of copy
`i` occupies block `i` of the first `L · cLen` qubits; it is sent in copy `i`, so stage `j < L`
does not touch the registers of later copies. -/
structure GluedServer (lam τ n L : ℕ) where
  /-- The underlying stage server. -/
  srv : StageServer (L * msgLen lam τ n) (L + 2)
  /-- Messages arrive in their copy. -/
  arrival : ∀ j : Fin (L + 2), j.val < L →
    (srv.stages j).Avoids (LaterCopyWire (cLen := msgLen lam τ n) (L := L) j.val)

/-- The success probability in the experiment of Lemma 5.3 with target `t*`: run the glued
protocol (`L` sequential copies, uniform permutations, gluing), give the server
`{Y_{t,0}, Y_{t,1}}_{t ≠ t*}` after the client's output, and ask for `(Y_{t*,0}, Y_{t*,1})`; the
server wins if no copy's check fails and its answer is correct. -/
def gluedSucc {lam τ n L : ℕ} (fk : Basis lam → Basis τ → Basis (n + n))
    (S : GluedServer lam τ n L) (ts : Basis τ) : ℝ :=
  avg fun X : Fin L → ClawRand lam τ n => avg fun π : Fin L → Equiv.Perm (Basis τ) =>
    S.srv.winProb
      (WithLp.toLp 2 fun z => ∏ i : Fin L, clawMessage fk (X i) (blockOf z i))
      (fun hist =>
        if h : hist.length < L then clawTable fk (X ⟨hist.length, h⟩)
        else if hist.length = L then permsStr π
        else ((domainList τ).filter (· ≠ ts)).flatMap fun t =>
          gluedY fk X π (hist.getD L []) t false ++ gluedY fk X π (hist.getD L []) t true)
      (fun hist => decide ((∀ i : Fin L, ClawValid (X i) (ofBits _ (hist.getD i.val []))) ∧
        hist.getD (L + 1) [] =
          gluedY fk X π (hist.getD L []) ts false ++ gluedY fk X π (hist.getD L []) ts true))

/-- The honest abort probability of the glued protocol with `L` copies: one minus the probability
that every copy passes (copies are independent). -/
def gluedHonestAbort (lam τ n L : ℕ) : ℝ :=
  1 - avg fun X : Fin L → ClawRand lam τ n => ∏ i, honestPassProb (X i)

/-! ### The gluing operation (§5, step (iii)) -/

/-- The amplitude of a claw on index `Bool × S` (leading qubit, string register):
`(|0, a⟩ + |1, b⟩)/√2`. -/
def clawAmp {S : Type} [DecidableEq S] (a b : S) (z : Bool × S) : ℂ :=
  if z.2 = (if z.1 then b else a) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- The honest server's claws before gluing, for every `t` the `L + 1` claws
`|ψ_{y^{(i)}_{π_i(t),0}, y^{(i)}_{π_i(t),1}}⟩`, `i = 0, …, L`: `⊗_t ⊗_i`. -/
def clawsBeforeGluing {τ n L : ℕ} (a b : Fin (L + 1) → Basis τ → Basis n) :
    EuclideanSpace ℂ (Basis τ → Fin (L + 1) → Bool × Basis n) :=
  WithLp.toLp 2 fun z => ∏ t : Basis τ, ∏ i : Fin (L + 1), clawAmp (a i t) (b i t) (z t i)

/-- For every `t`, `CNOT` from the leading qubit of claw `0` to the leading qubit of each claw
`i ≥ 1` (a permutation of the computational basis, its own inverse). -/
def gluingCNOTs {τ n L : ℕ} :
    Matrix (Basis τ → Fin (L + 1) → Bool × Basis n) (Basis τ → Fin (L + 1) → Bool × Basis n) ℂ :=
  Matrix.of fun y z =>
    if y = (fun t i => (xor (z t i).1 (decide (i ≠ 0) && (z t 0).1), (z t i).2)) then 1 else 0

/-- The (unnormalized) post-measurement state after the `CNOT`s when the leading qubits `i ≥ 1`
are measured with outcomes `e t i` and discarded: a state on one leading qubit and the `L + 1`
strings, for every `t`. -/
def glue {τ n L : ℕ} (e : Basis τ → Fin (L + 1) → Bool)
    (v : EuclideanSpace ℂ (Basis τ → Fin (L + 1) → Bool × Basis n)) :
    EuclideanSpace ℂ (Basis τ → Bool × (Fin (L + 1) → Basis n)) :=
  WithLp.toLp 2 fun z =>
    (act gluingCNOTs v) (fun t i => (if i = 0 then (z t).1 else e t i, (z t).2 i))

/-- The glued claws `⊗_t |ψ_{Y_{t,0}, Y_{t,1}}⟩` with `Y_{t,b}` of Eq. (8): block `i` of `Y_{t,0}`
is `y^{(i)}_{e_{i,t}}`, block `i` of `Y_{t,1}` is `y^{(i)}_{1 ⊕ e_{i,t}}` (`e_{0,t} = 0`). -/
def gluedClaws {τ n L : ℕ} (a b : Fin (L + 1) → Basis τ → Basis n)
    (e : Basis τ → Fin (L + 1) → Bool) :
    EuclideanSpace ℂ (Basis τ → Bool × (Fin (L + 1) → Basis n)) :=
  WithLp.toLp 2 fun z => ∏ t : Basis τ,
    clawAmp (fun i => if i ≠ 0 ∧ e t i then b i t else a i t)
      (fun i => if i ≠ 0 ∧ e t i then a i t else b i t) (z t)

end QMACollapse

end


