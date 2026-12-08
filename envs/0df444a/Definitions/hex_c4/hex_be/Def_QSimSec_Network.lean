-- Prove2me | Definitions.hex_c4.hex_be.Def_QSimSec_Network
-- name    : QSimSec_Network
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:15.064863+00:00
-- url     : https://prove2.me/theorems/c4be5bdb-2cbc-5e02-949f-8b8fc5af1b9b
-- title:
--   Quantum networks: alphabet setup, ports, machines, buffers, collections, completion, closed collections, the run and views
-- statement:
--   **Alphabet.** A `Setup` is a countable alphabet $\Sigma$ with symbols $1$ and $\sim$, the port name $\mathsf{clk}$, an injective encoding of $1,2,\dots$ as nonempty words, an injective encoding of message queues as words (empty queue $=\varepsilon$), and an injective pairing of words with $\mathrm{pair}(\varepsilon,\varepsilon)=\varepsilon$, $\mathrm{pair}(1^k,1^k)=1^k$ (used for the states of a combination).
--
--   **Definition 1.** A port is $(n,l,d)$ with $l\in\{\varepsilon,\leftrightarrow,\triangleleft\}$ (simple, buffer, clock) and $d\in\{!,?\}$. The low-level complement: $(p!)^c=p^{\leftrightarrow}?$, $(p?)^c=p^{\leftrightarrow}!$, $(p^{\triangleleft}!)^c=p^{\triangleleft}?$ and conversely. $\mathsf{clk}^{\triangleleft}?$ is the master-clock port.
--
--   **Definition 2.** A machine is $(\mathrm{name},\mathrm{Ports},\mathrm{CPorts},\mathrm{QStates},\mathrm{CStates},\Delta,l,\mathrm{Fin})$ with $\mathrm{name}\in\Sigma^+$, $\mathrm{Ports}$ a sequence of distinct ports (names in $\Sigma^+$), $\mathrm{CPorts}\subseteq\mathrm{Ports}$ containing all clock ports, $\varepsilon\in\mathrm{QStates}\subseteq\Sigma^*$, $1^k\in\mathrm{CStates}\subseteq\Sigma^*$ for $k\ge1$, $\Delta$ a trace-preserving superoperator on $H_M=\mathbb C^{\mathrm{QStates}}\otimes\mathbb C^{\mathrm{CStates}}\otimes\mathbb C^{I}\otimes\mathbb C^{O}$ ($I\times O=(\Sigma^*)^{\mathrm{Ports}}$), $l:\mathrm{CStates}\times\mathrm{in}(\mathrm{Ports})\to\{0,\infty\}$, $\mathrm{Fin}\subseteq\mathrm{CStates}$. Simple machines have only simple ports and clock out-ports; a master scheduler has in addition $\mathsf{clk}^{\triangleleft}?$.
--
--   **Definition 3.** The buffer $\tilde p=(p\!\sim,(p^{\leftrightarrow}?,p^{\leftrightarrow}!,p^{\triangleleft}?),\{p^{\triangleleft}?\},\mathrm{Queue},\{1^k\},\Delta_{\mathrm{buff}},\infty,\emptyset)$; $\Delta_{\mathrm{buff}}$: if $p^{\leftrightarrow}?$ is nonempty append its content to the queue; measure the clock input $i$; prepare $|\varepsilon\rangle$ in $p^{\leftrightarrow}!$; measure the queue length $n$; if $i$ encodes $j$ with $1\le j\le n$, move the $j$-th message to $p^{\leftrightarrow}!$.
--
--   **Definitions 4, 5.** A collection is a finite set of simple machines, master schedulers and buffers with pairwise different names and pairwise disjoint port sets. $\mathrm{free}(\hat C)=\{p\in\mathrm{ports}(\hat C):p^c\notin\mathrm{ports}(\hat C)\}$. The completion $[\hat C]$ adds the buffer $\tilde n$ for every name $n$ of a port other than $\mathsf{clk}^{\triangleleft}?$. $\hat C$ is closed if $\hat C$ and $[\hat C]$ are collections, $\mathrm{free}([\hat C])=\{\mathsf{clk}^{\triangleleft}?\}$, and $\hat C$ contains a master scheduler (the machine $X$ of Definition 6).
--
--   **Definition 6.** For a closed $\hat C$ and $k\ge1$, the run is the measurement process on $\bigotimes_{M\in[\hat C]}H_M$ of Steps 1-15 (initial states $|\varepsilon\rangle$, $|1^k\rangle$, empty ports; master scheduler activated via $\mathsf{clk}^{\triangleleft}?$; Step 3 measures the classical state $s$; Step 4 exits or returns to Step 2 at final states; Step 5 erases in-ports with $l(s,p)=0$; Step 6 measures the classical in-ports $I$; Step 7 returns to Step 2 if all in-ports are empty, else $P$ is the set of nonempty ones; Step 8 applies $\Delta$; Step 9 measures $s'$ and the classical out-ports $O$; Step 10 appends $(\mathrm{name},s,I,s',O,P)$; Steps 11-15 deliver messages through the buffers and choose the next machine). `runDist C k t` is the probability that the trace begins with $t$.
--
--   **Definition 12.** $\mathrm{view}_{\hat C,k}(M)$ is the subsequence of the records named $\mathrm{name}_M$ (`viewDist`).
--
--   **Formalization Note** The global basis labels are the quantum and classical labels of each machine (indexed by name) and the content of each port; coordinates outside $[\hat C]$ stay fixed. The run is executed round by round: a round starts at Step 2 or Step 3 and ends with a record, an exit, or a return to Step 2. Its measurement outcomes $(s,I,P,s',O,\text{emptiness of }s^{\leftrightarrow}!)$ index the branches; outcome fields that the round does not measure must take their default value, so paths correspond one-to-one to branches. The prefix probability of $t\ne[]$ is the sum over all paths whose records are exactly $t$ and whose last round appended a record of the trace of the branch state. A run that cycles through Steps 2-7 forever keeps its finite trace. The master scheduler and the receiving machine of Step 15 are chosen by `Classical.epsilon`; in a closed collection they are unique. Typos corrected: the buffer's classical port is $p^{\triangleleft}?$ (printed $\{p^{\triangleleft}!\}$); $[\hat C]$ contains $\hat C$; the global space is over $[\hat C]$; Steps 13-14 use $O_{s^{\triangleleft}!}$. The printed "$0\in\mathrm{QStates}$" is read as $\varepsilon\in\mathrm{QStates}$.
-- source:
--   D. Unruh, Simulatable Security for Quantum Protocols, arXiv:quant-ph/0409125v2, Definitions 1-6 (pp. 23-31), Definition 12 (pp. 34-35)

import Mathlib
import Definitions.hex_8d.hex_09.Def_QSimSec_Quantum
import Definitions.hex_6a.hex_f3.Def_QSimSec_Distributions

open scoped ENNReal NNReal

noncomputable section

namespace QSimSec

open Classical

/-!
# Quantum networks with scheduling (Section 2, Definitions 1-6 and 12)

D. Unruh, *Simulatable Security for Quantum Protocols*, arXiv:quant-ph/0409125v2, Section 1.15
(p. 21), Section 2 (pp. 22-31), Definition 12 (pp. 34-35).

**Alphabet (`Setup`).** The paper never fixes `Σ`. A setup is a countable alphabet `Σ` with the
symbol `1` (initial classical states `1^k`, the master-clock input `1`), the symbol `∼` (buffer
names `n∼`), the word `clk` (name of the master-clock port), an injective encoding of the natural
numbers `1, 2, …` as nonempty words (p. 27), an injective encoding of queues as words with the empty
queue encoded as `ε` (p. 26), and an injective pairing of words used for the states of a combination
(Definition 15) with `pair ε ε = ε` and `pair 1^k 1^k = 1^k`, so that the combination's initial
states are the required ones. Every theorem is stated for every setup.

**Ports (Definition 1).** `(n, l, d) ∈ Σ⁺ × {ε, ↔, ⊳} × {!, ?}`; `Port.comp` is the low-level
complement (p. 27).

**Machines (Definition 2).** `Machine` is the tuple `(name, Ports, CPorts, QStates, CStates, Δ, l,
Fin)`; `IsMachine` collects the conditions of Definition 2. The space of `M` is
`H_M = ℂ^{QStates} ⊗ ℂ^{CStates} ⊗ ℂ^{I} ⊗ ℂ^{O}`, `I × O = (Σ*)^{Ports}`; its basis labels are
`LB σ M.ports = Σ* × Σ* × (Ports → Σ*)` (quantum label, classical label, content of every port),
and `Δ` is a trace-preserving superoperator on the subspace with quantum label in `QStates` and
classical label in `CStates`.

**Buffers (Definition 3), collections (Definition 4), completion and closed collections
(Definition 5).**

**Run (Definition 6).** The global space `⊗_{M ∈ [Ĉ]} H_M` has the basis labels `GState σ`: the
quantum and the classical label of every machine (indexed by machine name; machine names in a
collection are pairwise different) and the content of every port (ports of different machines are
different). Coordinates of names and ports outside the network stay `ε`/`1^k` throughout and play no
role. The run algorithm is executed as a branching process: one *round* starts at Step 2 or at
Step 3 and ends when a record is appended (Step 10, followed by Steps 11-15), at an exit (Step 4), or
at a jump back to Step 2 without a record (Steps 4, 7). A round is resolved by its measurement
outcomes (`RoundOutcome`: `s`, `I`, `P`, `s'`, `O` and the emptiness of `s↔!` in Step 14); fields
that the round does not measure must hold their default value, so that paths of outcomes correspond
one-to-one to measurement branches. `runDist C k t` is the probability that the trace begins with
`t`: the sum, over all finite paths of rounds whose appended records are exactly `t` and whose last
round appended a record, of the trace of the unnormalized post-measurement state. Non-terminating
runs give infinite traces, and a run that loops through Steps 2-7 forever without adding records
has the finite trace written so far.

**Views (Definition 12).** `viewDist C k M` is the image of `runDist C k` under keeping the records
whose name is `name_M`.
-/

/-- The alphabet `Σ` and the encodings the paper assumes. -/
structure Setup where
  /-- the alphabet `Σ` -/
  Sym : Type
  countable : Countable Sym
  /-- the symbol `1` -/
  one : Sym
  /-- the symbol `∼` of buffer names `n∼` -/
  tilde : Sym
  /-- the name `clk` of the master-clock port -/
  clkName : List Sym
  clkName_ne : clkName ≠ []
  /-- natural numbers `1, 2, …` encoded as nonempty words (p. 27) -/
  natEnc : ℕ → List Sym
  natEnc_ne : ∀ n, 1 ≤ n → natEnc n ≠ []
  natEnc_inj : ∀ m n, 1 ≤ m → 1 ≤ n → natEnc m = natEnc n → m = n
  /-- queues `(n; m₁, …, mₙ)` encoded as words, the empty queue as `ε` (p. 26) -/
  queueEnc : List (List Sym) → List Sym
  queueEnc_inj : Function.Injective queueEnc
  queueEnc_nil : queueEnc [] = []
  /-- pairs of words encoded as words (states of a combination, Definition 15) -/
  pair : List Sym → List Sym → List Sym
  unpair : List Sym → List Sym × List Sym
  unpair_pair : ∀ a b, unpair (pair a b) = (a, b)
  pair_nil : pair [] [] = []
  pair_ones : ∀ k, 1 ≤ k → pair (List.replicate k one) (List.replicate k one) = List.replicate k one

variable {σ : Setup}

/-- Words `Σ*`. -/
abbrev Word (σ : Setup) := List σ.Sym

/-- Port labels: `ε` (simple), `↔` (buffer), `⊳` (clock). -/
inductive Label
  | simple
  | buffer
  | clock

/-- Port directions: `!` (out), `?` (in). -/
inductive Dir
  | out
  | inn

/-- Definition 1: a port `(n, l, d)`. (Nonemptiness of `n` is required in `IsMachine`.) -/
structure Port (σ : Setup) where
  name : Word σ
  label : Label
  dir : Dir

/-- The low-level complement (p. 27): `(p!)ᶜ = p↔?`, `(p?)ᶜ = p↔!`, `(p⊳!)ᶜ = p⊳?`,
`(p↔?)ᶜ = p!`, `(p↔!)ᶜ = p?`, `(p⊳?)ᶜ = p⊳!`. -/
def Port.comp (p : Port σ) : Port σ :=
  match p.label, p.dir with
  | .simple, .out => ⟨p.name, .buffer, .inn⟩
  | .simple, .inn => ⟨p.name, .buffer, .out⟩
  | .clock, .out => ⟨p.name, .clock, .inn⟩
  | .buffer, .inn => ⟨p.name, .simple, .out⟩
  | .buffer, .out => ⟨p.name, .simple, .inn⟩
  | .clock, .inn => ⟨p.name, .clock, .out⟩

/-- The master-clock port `clk⊳?`. -/
def clk (σ : Setup) : Port σ := ⟨σ.clkName, .clock, .inn⟩

/-- The values `0` (ignore the input) and `∞` (read it) of a length function. -/
inductive LenVal
  | zero
  | infty

/-- Basis labels of `H_M = ℂ^{QStates} ⊗ ℂ^{CStates} ⊗ ℂ^{I} ⊗ ℂ^{O}` for a machine with port
sequence `ports`: quantum label, classical label, content of each port. -/
abbrev LB (σ : Setup) (ports : List (Port σ)) := Word σ × Word σ × ({p // p ∈ ports} → Word σ)

/-- Definition 2: a machine `(name, Ports, CPorts, QStates, CStates, Δ, l, Fin)` (data; the
conditions are `IsMachine`). -/
structure Machine (σ : Setup) where
  name : Word σ
  ports : List (Port σ)
  cports : Set (Port σ)
  qstates : Set (Word σ)
  cstates : Set (Word σ)
  Δ : Kernel (LB σ ports) → Kernel (LB σ ports)
  len : Word σ → Port σ → LenVal
  fin : Set (Word σ)

instance : Inhabited (Machine σ) :=
  ⟨⟨[], [], ∅, ∅, ∅, id, fun _ _ => .infty, ∅⟩⟩

/-- `1^k`. -/
def ones (σ : Setup) (k : ℕ) : Word σ := List.replicate k σ.one

/-- Basis labels of `ℂ^{QStates} ⊗ ℂ^{CStates} ⊗ ℂ^{I} ⊗ ℂ^{O}` inside `LB`. -/
def validLocal (M : Machine σ) : Set (LB σ M.ports) := {x | x.1 ∈ M.qstates ∧ x.2.1 ∈ M.cstates}

/-- Definition 2: the conditions on a machine. `name ∈ Σ⁺`; `Ports` a sequence of distinct ports
with names in `Σ⁺`; `CPorts ⊆ Ports` contains every clock port; `ε ∈ QStates` (the run initialises
the quantum state to `|ε⟩`); `1^k ∈ CStates` for every `k ∈ ℕ`; `Δ` a trace-preserving
superoperator on `ℂ^{QStates} ⊗ ℂ^{CStates} ⊗ ℂ^{I} ⊗ ℂ^{O}`; `Fin ⊆ CStates`. -/
structure IsMachine (M : Machine σ) : Prop where
  name_ne : M.name ≠ []
  port_name_ne : ∀ p ∈ M.ports, p.name ≠ []
  nodup : M.ports.Nodup
  cports_sub : ∀ p ∈ M.cports, p ∈ M.ports
  clock_classical : ∀ p ∈ M.ports, p.label = .clock → p ∈ M.cports
  eps_qstate : [] ∈ M.qstates
  ones_cstate : ∀ k, 1 ≤ k → ones σ k ∈ M.cstates
  delta : IsTPSuperopOn (validLocal M) M.Δ
  fin_sub : M.fin ⊆ M.cstates

/-- A simple machine: only simple ports and clock out-ports (p. 23). -/
def IsSimple (M : Machine σ) : Prop :=
  IsMachine M ∧ ∀ p ∈ M.ports, p.label = .simple ∨ (p.label = .clock ∧ p.dir = .out)

/-- A master scheduler: the ports of a simple machine and the master-clock port `clk⊳?` (p. 23). -/
def IsMaster (M : Machine σ) : Prop :=
  IsMachine M ∧ clk σ ∈ M.ports ∧
    ∀ p ∈ M.ports, p = clk σ ∨ p.label = .simple ∨ (p.label = .clock ∧ p.dir = .out)

/-! ### Buffers (Definition 3) -/

section Buffer

variable {ports : List (Port σ)}

/-- The subsystem `H_p` of a port `p` of a machine. -/
def lbPort (p : Port σ) (hp : p ∈ ports) : Lens (LB σ ports) (Word σ) :=
  ⟨fun x => x.2.2 ⟨p, hp⟩, fun x u => (x.1, x.2.1, Function.update x.2.2 ⟨p, hp⟩ u)⟩

/-- Decoding of a queue from its word encoding (`none` if the word encodes no queue). -/
def queueDec (σ : Setup) (w : Word σ) : Option (List (Word σ)) :=
  if h : ∃ ms, σ.queueEnc ms = w then some (Classical.choose h) else none

/-- The current queue length `n` of a buffer state. -/
def queueLen (σ : Setup) (w : Word σ) : ℕ :=
  match queueDec σ w with
  | some ms => ms.length
  | none => 0

end Buffer

/-- The ports `p↔?, p↔!, p⊳?` of the buffer `p̃`. -/
def bufPorts (n : Word σ) : List (Port σ) :=
  [⟨n, .buffer, .inn⟩, ⟨n, .buffer, .out⟩, ⟨n, .clock, .inn⟩]

theorem mem_bufPorts_in (n : Word σ) : (⟨n, .buffer, .inn⟩ : Port σ) ∈ bufPorts n := by
  simp [bufPorts]

theorem mem_bufPorts_out (n : Word σ) : (⟨n, .buffer, .out⟩ : Port σ) ∈ bufPorts n := by
  simp [bufPorts]

theorem mem_bufPorts_clk (n : Word σ) : (⟨n, .clock, .inn⟩ : Port σ) ∈ bufPorts n := by
  simp [bufPorts]

/-- Definition 3: the state-transition operator `Δ_buff` of the buffer `p̃` on
`ℂ^{Queue} ⊗ ℂ^{{1^k}} ⊗ H_{p↔?} ⊗ H_{p⊳?} ⊗ H_{p↔!}`, the measurement process
1. measure whether `p↔?` holds `|ε⟩`; if not, `|(n; m₁…mₙ)⟩ ⊗ |in⟩ ↦ |(n+1; m₁…mₙ, in)⟩ ⊗ |ε⟩`;
2. complete measurement of `p⊳?`, outcome `i`;
3. prepare `|ε⟩` in `p↔!`;
4. measure the queue length `n`;
5. if `i` encodes a natural number `j` with `1 ≤ j ≤ n`, move the `j`-th message to `p↔!`:
   `|(n; m₁…mₙ)⟩ ⊗ |ε⟩ ↦ |(n − 1; m₁…m_{j−1}, m_{j+1}…mₙ)⟩ ⊗ |m_j⟩`. -/
def deltaBuff (n : Word σ) (ρ : Kernel (LB σ (bufPorts n))) : Kernel (LB σ (bufPorts n)) :=
  let Lin := lbPort (ports := bufPorts n) _ (mem_bufPorts_in n)
  let Lout := lbPort (ports := bufPorts n) _ (mem_bufPorts_out n)
  let Lclk := lbPort (ports := bufPorts n) _ (mem_bufPorts_clk n)
  -- Step 1: append the input to the queue
  let tApp : LB σ (bufPorts n) → LB σ (bufPorts n) := fun x =>
    match queueDec σ x.1 with
    | some ms => (σ.queueEnc (ms ++ [Lin.get x]), (Lin.set x []).2)
    | none => x
  let ρ₁ := measureThen (fun x => decide (Lin.get x = [])) (fun e τ => if e then τ else mapK tApp τ) ρ
  -- Step 5: move message `j` to the out-port
  let tRem (j : ℕ) : LB σ (bufPorts n) → LB σ (bufPorts n) := fun x =>
    match queueDec σ x.1 with
    | some ms => (σ.queueEnc (ms.eraseIdx (j - 1)), (Lout.set x (ms.getD (j - 1) [])).2)
    | none => x
  -- Steps 2-5
  measureThen Lclk.get (fun i τ =>
    measureThen (fun x => queueLen σ x.1) (fun len υ =>
      if h : ∃ j, 1 ≤ j ∧ j ≤ len ∧ i = σ.natEnc j then mapK (tRem (Classical.choose h)) υ else υ)
      (prepK Lout [] τ)) ρ₁

/-- Definition 3: the buffer `p̃ := (p∼, (p↔?, p↔!, p⊳?), {p⊳?}, Queue, {1^k}, Δ_buff, ∞, ∅)`. -/
def buffer (n : Word σ) : Machine σ where
  name := n ++ [σ.tilde]
  ports := bufPorts n
  cports := {⟨n, .clock, .inn⟩}
  qstates := Set.range σ.queueEnc
  cstates := {w | ∃ k, 1 ≤ k ∧ w = ones σ k}
  Δ := deltaBuff n
  len := fun _ _ => .infty
  fin := ∅

/-- A buffer machine `ñ`, `n ∈ Σ⁺`. -/
def IsBuffer (M : Machine σ) : Prop := ∃ n : Word σ, n ≠ [] ∧ M = buffer n

/-! ### Collections (Definitions 4, 5) -/

/-- `ports(Ĉ)`: all ports of all machines of `Ĉ`. -/
def portsOf (C : Set (Machine σ)) : Set (Port σ) := {p | ∃ M ∈ C, p ∈ M.ports}

/-- Definition 4: a collection: a finite set of machines, each a simple machine, a master
scheduler or a buffer, with pairwise different names and pairwise disjoint port sets. -/
structure IsCollection (C : Set (Machine σ)) : Prop where
  finite : C.Finite
  kinds : ∀ M ∈ C, IsSimple M ∨ IsMaster M ∨ IsBuffer M
  names : ∀ M ∈ C, ∀ M' ∈ C, M.name = M'.name → M = M'
  disjoint : ∀ M ∈ C, ∀ M' ∈ C, M ≠ M' → ∀ p ∈ M.ports, p ∉ M'.ports

/-- `free(Ĉ) = {p ∈ ports(Ĉ) : pᶜ ∉ ports(Ĉ)}` (p. 28). -/
def free (C : Set (Machine σ)) : Set (Port σ) := {p | p ∈ portsOf C ∧ p.comp ∉ portsOf C}

/-- Definition 5: the completion `[Ĉ]`: `Ĉ` together with the buffer `ñ` for every name `n` of a
port of `Ĉ` other than `clk⊳?`. -/
def completion (C : Set (Machine σ)) : Set (Machine σ) :=
  C ∪ {B | ∃ p ∈ portsOf C, p ≠ clk σ ∧ B = buffer p.name}

/-- Definition 5: `Ĉ` is closed: `Ĉ` and its completion are collections,
`free([Ĉ]) = {clk⊳?}`, and `Ĉ` contains a master scheduler (Definition 6: "Let `X` denote the
master scheduler of `Ĉ`"; p. 23: the master scheduler is the machine with `clk⊳?`). -/
def IsClosed (C : Set (Machine σ)) : Prop :=
  IsCollection C ∧ IsCollection (completion C) ∧ free (completion C) = {clk σ} ∧
    ∃ X ∈ C, IsMaster X

/-- The master scheduler `X` of `Ĉ`. -/
def masterOf (C : Set (Machine σ)) : Machine σ := Classical.epsilon (fun M => M ∈ C ∧ IsMaster M)

/-- The machine of `Ĉ` owning the port `p`. -/
def ownerOf (C : Set (Machine σ)) (p : Port σ) : Machine σ :=
  Classical.epsilon (fun M => M ∈ C ∧ p ∈ M.ports)

/-! ### The run (Definition 6) -/

/-- Basis labels of the global space `⊗_{M ∈ [Ĉ]} H_M`: quantum and classical label of every
machine (by name) and the content of every port. -/
abbrev GState (σ : Setup) := (Word σ → Word σ) × (Word σ → Word σ) × (Port σ → Word σ)

/-- The subsystem `H_p` of the port `p`. -/
def portLens (p : Port σ) : Lens (GState σ) (Word σ) :=
  ⟨fun g => g.2.2 p, fun g u => (g.1, g.2.1, Function.update g.2.2 p u)⟩

/-- The `H_M`-part of a global basis label. -/
def locOf (M : Machine σ) (g : GState σ) : LB σ M.ports :=
  (g.1 M.name, g.2.1 M.name, fun p => g.2.2 p.1)

/-- Replace the `H_M`-part of a global basis label. -/
def mergeLoc (M : Machine σ) (a : LB σ M.ports) (g : GState σ) : GState σ :=
  (Function.update g.1 M.name a.1, Function.update g.2.1 M.name a.2.1,
    fun p => if h : p ∈ M.ports then a.2.2 ⟨p, h⟩ else g.2.2 p)

/-- Apply `Δ_M` to `H_M`, i.e. `Δ_M ⊗ 1` on the global space (block-wise). -/
def applyLocal (M : Machine σ) (ρ : Kernel (GState σ)) : Kernel (GState σ) :=
  fun g g' => M.Δ (fun a b => ρ (mergeLoc M a g) (mergeLoc M b g')) (locOf M g) (locOf M g')

/-- A record `(name, s, I, s', O, P)` of the trace (Step 10). `I` and `O` are the contents of the
classical in- and out-ports of the machine (`ε` at every other port); `P` is the set of nonempty
in-ports. -/
structure Record (σ : Setup) where
  name : Word σ
  s : Word σ
  I : Port σ → Word σ
  s' : Word σ
  O : Port σ → Word σ
  P : Set (Port σ)

/-- The measurement outcomes of one round: `s` (Step 3), `I` (Step 6), `P` (Step 7), `s'` and `O`
(Step 9), and whether `s↔!` was empty (Step 14). -/
structure RoundOutcome (σ : Setup) where
  s : Word σ
  I : Port σ → Word σ
  P : Set (Port σ)
  s' : Word σ
  O : Port σ → Word σ
  empty14 : Bool

/-- Where a round starts: Step 2, Step 3 with current scheduler `M`, or after the exit. -/
inductive Entry (σ : Setup)
  | step2
  | step3 (M : Machine σ)
  | done

/-- The everywhere-`ε` port assignment. -/
def noPorts : Port σ → Word σ := fun _ => []

/-- Step 6 outcome map: contents of the classical in-ports of `M`. -/
def inCVal (M : Machine σ) (g : GState σ) : Port σ → Word σ :=
  fun p => if p ∈ M.ports ∧ p.dir = .inn ∧ p ∈ M.cports then g.2.2 p else []

/-- Step 9 outcome map: contents of the classical out-ports of `M`. -/
def outCVal (M : Machine σ) (g : GState σ) : Port σ → Word σ :=
  fun p => if p ∈ M.ports ∧ p.dir = .out ∧ p ∈ M.cports then g.2.2 p else []

/-- Step 7 outcome map: the set of nonempty in-ports of `M`. -/
def nonemptyIn (M : Machine σ) (g : GState σ) : Set (Port σ) :=
  {p | p ∈ M.ports ∧ p.dir = .inn ∧ g.2.2 p ≠ []}

/-- Step 5: prepare `|ε⟩` in every in-port `p` of `M` with `l_M(s, p) = 0`. -/
def eraseIgnored (M : Machine σ) (s : Word σ) (ρ : Kernel (GState σ)) : Kernel (GState σ) :=
  M.ports.foldl (fun τ p =>
    if p.dir = .inn ∧ M.len s p = .zero then prepK (portLens p) [] τ else τ) ρ

/-- Step 11: for each simple out-port `p!` of `M`, measure whether it is empty; if not, `MOVE` its
content to `p↔?` and switch the buffer `p̃`. -/
def deliverOut (M : Machine σ) (ρ : Kernel (GState σ)) : Kernel (GState σ) :=
  M.ports.foldl (fun τ p =>
    if p.label = .simple ∧ p.dir = .out then
      restrictK (fun g => decide (g.2.2 p = [])) true τ +
        applyLocal (buffer p.name)
          (moveK (portLens p) (portLens p.comp) [] (restrictK (fun g => decide (g.2.2 p = [])) false τ))
    else τ) ρ

/-- Step 12: prepare `|ε⟩` in every port of `M`. -/
def eraseAll (M : Machine σ) (ρ : Kernel (GState σ)) : Kernel (GState σ) :=
  M.ports.foldl (fun τ p => prepK (portLens p) [] τ) ρ

/-- Step 13: the first clock out-port of `CPorts_M`, in the order of `Ports_M`, with nonempty
output `O`. -/
def firstClock (M : Machine σ) (O : Port σ → Word σ) : Option (Port σ) :=
  M.ports.find? (fun p => decide (p.label = .clock ∧ p.dir = .out ∧ p ∈ M.cports ∧ O p ≠ []))

/-- One round of the run algorithm from Step 3 with current scheduler `M`, for the outcomes `ro`:
the next entry point, the unnormalized post-measurement state, and the appended record. -/
def roundFrom3 (C : Set (Machine σ)) (M : Machine σ) (ρ : Kernel (GState σ))
    (ro : RoundOutcome σ) : Entry σ × Kernel (GState σ) × Option (Record σ) :=
  -- Step 3
  let ρs := restrictK (fun g => g.2.1 M.name) ro.s ρ
  -- Step 4
  if ro.s ∈ M.fin then
    let ok := ro.I = noPorts ∧ ro.P = ∅ ∧ ro.s' = [] ∧ ro.O = noPorts ∧ ro.empty14 = false
    ((if M = masterOf C then .done else .step2), (if ok then ρs else 0), none)
  else
    -- Steps 5, 6, 7
    let ρ₃ := restrictK (nonemptyIn M) ro.P (restrictK (inCVal M) ro.I (eraseIgnored M ro.s ρs))
    if ro.P = ∅ then
      (.step2, (if ro.s' = [] ∧ ro.O = noPorts ∧ ro.empty14 = false then ρ₃ else 0), none)
    else
      -- Steps 8, 9, 10
      let ρ₅ := restrictK (fun g => (g.2.1 M.name, outCVal M g)) (ro.s', ro.O) (applyLocal M ρ₃)
      let r : Record σ := ⟨M.name, ro.s, ro.I, ro.s', ro.O, ro.P⟩
      -- Steps 11, 12
      let ρ₇ := eraseAll M (deliverOut M ρ₅)
      -- Step 13
      match firstClock M ro.O with
      | none => (.step2, (if ro.empty14 = false then ρ₇ else 0), some r)
      | some q =>
        -- Step 14
        let ρ₉ := applyLocal (buffer q.name) (prepK (portLens ⟨q.name, .clock, .inn⟩) (ro.O q) ρ₇)
        let ρ₁₀ := restrictK (fun g => decide (g.2.2 ⟨q.name, .buffer, .out⟩ = [])) ro.empty14 ρ₉
        if ro.empty14 then (.step2, ρ₁₀, some r)
        else
          -- Step 15
          (.step3 (ownerOf C ⟨q.name, .simple, .inn⟩),
            moveK (portLens ⟨q.name, .buffer, .out⟩) (portLens ⟨q.name, .simple, .inn⟩) [] ρ₁₀,
            some r)

/-- One round from an entry point; Step 2 makes the master scheduler current and prepares `|1⟩` in
`clk⊳?`. After the exit every continuation has probability `0`. -/
def round (C : Set (Machine σ)) : Entry σ → Kernel (GState σ) → RoundOutcome σ →
    Entry σ × Kernel (GState σ) × Option (Record σ)
  | .step2, ρ, ro => roundFrom3 C (masterOf C) (prepK (portLens (clk σ)) [σ.one] ρ) ro
  | .step3 M, ρ, ro => roundFrom3 C M ρ ro
  | .done, _, _ => (.done, 0, none)

/-- Step 1: the initial basis label: quantum state `ε`, classical state `1^k`, all ports empty. -/
def gInit (σ : Setup) (k : ℕ+) : GState σ := (fun _ => [], fun _ => ones σ k, fun _ => [])

/-- Step 1: the initial state `⊗_M |ε⟩⟨ε| ⊗ |1^k⟩⟨1^k| ⊗ |ε,…,ε⟩⟨ε,…,ε| ⊗ |ε,…,ε⟩⟨ε,…,ε|`. -/
def rhoInit (σ : Setup) (k : ℕ+) : Kernel (GState σ) :=
  fun g g' => if g = gInit σ k ∧ g' = gInit σ k then 1 else 0

/-- The state after a path of rounds: entry point, unnormalized state, records appended so far,
and whether the last round appended a record. -/
structure PathState (σ : Setup) where
  entry : Entry σ
  ρ : Kernel (GState σ)
  recs : List (Record σ)
  emitted : Bool

/-- Execute one more round. -/
def pathStep (C : Set (Machine σ)) (st : PathState σ) (ro : RoundOutcome σ) : PathState σ :=
  let r := round C st.entry st.ρ ro
  ⟨r.1, r.2.1, st.recs ++ r.2.2.toList, r.2.2.isSome⟩

/-- Execute a path of rounds from Step 1. -/
def pathState (C : Set (Machine σ)) (k : ℕ+) (path : List (RoundOutcome σ)) : PathState σ :=
  path.foldl (pathStep C) ⟨.step2, rhoInit σ k, [], false⟩

/-- Definition 6: `run_{Ĉ,k}`, the distribution of the trace, by its prefix probabilities:
`Pr[the trace begins with t]`. -/
def runDist (C : Set (Machine σ)) (k : ℕ+) : SeqDist (Record σ) := fun t =>
  if t = [] then 1 else
    ∑' path : List (RoundOutcome σ),
      if (pathState C k path).recs = t ∧ (pathState C k path).emitted = true then
        ENNReal.ofReal (trK (pathState C k path).ρ)
      else 0

/-- Definition 12: the view `view_{Ĉ,k}(M)`: the subsequence of `run_{Ĉ,k}` of the records named
`name_M`. -/
def viewDist (C : Set (Machine σ)) (k : ℕ+) (M : Machine σ) : SeqDist (Record σ) :=
  SeqDist.map (fun r => if r.name = M.name then some r else none) (runDist C k)

end QSimSec


