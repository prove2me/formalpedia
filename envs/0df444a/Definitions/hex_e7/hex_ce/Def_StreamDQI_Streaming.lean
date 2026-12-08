-- Prove2me | Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming
-- name    : StreamDQI_Streaming
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:41.806798+00:00
-- url     : https://prove2.me/theorems/e7cec5d9-b53d-5713-a2e3-3bbf703f7760
-- title:
--   Streaming HOPI and the machine models: stream orders, grouped orders, p-pass classical machines with 2^s states, time-charged classical and quantum one-pass algorithms
-- statement:
--   **Streams** (Problem 1.4): the $N=n\,|\Sigma|$ entries $(i,z,1[z\in S_i])$ arrive in an order $\sigma$, a bijection between positions $0,\dots,N-1$ and addresses $(i,z)$. A **grouped order** (Section 1.1) delivers the entries of each row consecutively, the rows in a fixed order.
--
--   **Classical $p$-pass algorithms with $s$ bits** (lower-bound model): a deterministic machine has $M=2^s$ states, an initial state, a transition for each pass, position and entry (an arbitrary function: unlimited time), and an output map from states to $u\in\mathbb F_q^K$; it reads the stream $p$ times in the same order. A randomized algorithm is a probability distribution over such machines (free randomness). `ClassicalSolves` is Problem 1.4's notion (every instance and order, probability $\ge0.99$); `classicalMuSuccess` is the success probability on $S\sim\mu$ in a given order.
--
--   **Time-charged classical one-pass algorithms** (`CStreamAlg`, upper bounds): an $s$-bit memory (space $s$), straight-line programs of randomized bit-RAM instructions ($d:=f(d,a,b)$ for any Boolean $f$, or $d:=$ a fair coin; locations are fixed bits or indirect addresses base $+$ pointer value), costing one unit plus the pointer lengths; each entry is written in binary into an input field before the update program; preprocessing, update and postprocessing times are the costs of the three programs (the update also pays for writing the entry); the answer is read in binary from an output field.
--
--   **One-pass quantum streaming algorithms** (`QStreamAlg`): $m$ qubits (classical bits are measured qubits; space $=m$), initially $|0\dots0\rangle$; instructions are arbitrary single-qubit unitaries, arbitrary two-qubit unitaries (p. 19, p. 24), computational-basis measurements of a qubit, and resets; density-matrix semantics. Each arriving entry is written classically into an input register, then a fixed update circuit is applied; times are gate counts (the update also pays for writing the entry). At the end every qubit is measured and $u$ is read from an output register. `QSolves`/`CSolves`: on every instance and every order, the output is an $\alpha$-approximate maximizer with probability $\ge0.99$.
--
--   **Formalization Note** The paper fixes no machine model beyond "space = maximum number of (qu)bits" and the three time measures; these are minimal models with exactly that accounting. Field elements are read from bits as binary numbers reduced mod $q$.
-- source:
--   arXiv:2610.01902v2, Problem 1.4 and the conventions of Section 1.1, p. 4; Section 4.2, p. 19; Section 5.2, p. 24; Section 6, p. 25

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

open Matrix

namespace StreamDQI

/-! Streaming HOPI and the three machine models
(arXiv:2610.01902v2, Problem 1.4 and the conventions of Section 1.1, p. 4; p. 19; p. 24). -/

/-- A stream address `(i, z) ∈ [n] × Σ`. -/
abbrev Addr (q ℓ : ℕ) : Type := Fin (q - 1) × Sym q ℓ

/-- The stream length `N = n · |Σ| = (q − 1) q^ℓ` (Problem 1.4). -/
abbrev streamLen (q ℓ : ℕ) : ℕ := (q - 1) * q ^ ℓ

/-- A stream order: the entries arrive one at a time in some order, i.e. a bijection between the
positions `0, …, N − 1` and the addresses (Problem 1.4). -/
abbrev StreamOrder (q ℓ : ℕ) [Fact q.Prime] : Type := Fin (streamLen q ℓ) ≃ Addr q ℓ

/-- The entry `(i, z, 1[z ∈ S_i])` arriving at position `t` (Problem 1.4). -/
def entryAt {q ℓ : ℕ} [Fact q.Prime] (S : Fin (q - 1) → Finset (Sym q ℓ)) (σ : StreamOrder q ℓ)
    (t : Fin (streamLen q ℓ)) : Addr q ℓ × Bool :=
  (σ t, decide ((σ t).2 ∈ S (σ t).1))

/-! ### Classical p-pass streaming algorithms with `s` bits (the lower-bound model) -/

/-- A deterministic `p`-pass streaming algorithm with `M` memory states: an initial state, a
transition for every pass, position and entry (arbitrary functions: unlimited time), and an
output map from the final state to a coefficient vector in `𝔽_q^K`. With `M = 2^s` this is a
streaming algorithm using `s` bits. -/
structure DetStreamAlg (q ℓ p M : ℕ) [Fact q.Prime] where
  init : Fin M
  trans : Fin p → Fin (streamLen q ℓ) → Addr q ℓ × Bool → Fin M → Fin M
  out : Fin M → (Fin (Kdim q ℓ) → ZMod q)

/-- The output of a deterministic `p`-pass algorithm that reads the stream `p` times in the same
order `σ`. -/
def DetStreamAlg.run {q ℓ p M : ℕ} [Fact q.Prime] (A : DetStreamAlg q ℓ p M)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (σ : StreamOrder q ℓ) : Fin (Kdim q ℓ) → ZMod q :=
  A.out ((List.finRange p).foldl
    (fun st π => (List.finRange (streamLen q ℓ)).foldl
      (fun st' t => A.trans π t (entryAt S σ t) st') st) A.init)

/-- A randomized classical `p`-pass streaming algorithm with `s` bits (a probability
distribution over deterministic ones with `2^s` states; it may use free randomness and unlimited
time) **solves `(α, q, ℓ)`-HOPI** if on every instance and every stream order it outputs an
`α`-approximate maximizer with probability at least `0.99` (Problem 1.4, p. 4). -/
def ClassicalSolves {q ℓ p M : ℕ} [Fact q.Prime] (α : ℝ) (A : PMF (DetStreamAlg q ℓ p M)) : Prop :=
  ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S → ∀ σ : StreamOrder q ℓ,
    (0.99 : ℝ) ≤ (A.toOuterMeasure {D | IsApproxMax α S (D.run S σ)}).toReal

/-- A **grouped order** (Section 1.1, p. 4): the entries of each row `i` arrive consecutively, the
rows in some fixed order `π` (the group order) and the entries within a group in any fixed
order: the entry at position `t` belongs to the row of rank `⌊t / |Σ|⌋`. -/
def IsGroupedOrder {q ℓ : ℕ} [Fact q.Prime] (σ : StreamOrder q ℓ) : Prop :=
  ∃ π : Fin (q - 1) ≃ Fin (q - 1), ∀ t : Fin (streamLen q ℓ), ((π (σ t).1 : ℕ)) = (t : ℕ) / q ^ ℓ

/-- The success probability of a randomized classical `p`-pass streaming algorithm in the order
`σ` on a uniformly random instance: the probability, over `S ∼ µ` (independent uniform lists of
size `(|Σ| − 1)/2`, i.e. `S` uniform on `instances q ℓ`) and the algorithm's randomness, that it
outputs an `α`-approximate maximizer (Section 1.1 and Section 6, p. 25). An algorithm that
solves every instance in the order `σ` with probability `≥ 0.99` (`ClassicalSolves`) has success
probability `≥ 0.99` here. -/
noncomputable def classicalMuSuccess {q ℓ p M : ℕ} [Fact q.Prime] (α : ℝ)
    (A : PMF (DetStreamAlg q ℓ p M)) (σ : StreamOrder q ℓ) : ℝ :=
  (∑ S ∈ instances q ℓ, (A.toOuterMeasure {D | IsApproxMax α S (D.run S σ)}).toReal) /
    ((instances q ℓ).card : ℝ)

/-! ### Encodings shared by the time-charged models -/

/-- The binary code of an entry `(i, z, b)`: `2 (i · q^ℓ + ∑_j z_j q^j) + b`, with `i ∈ {0, …, n−1}`
the Lean index of the row and `z_j ∈ {0, …, q − 1}`. -/
def entryCode (q ℓ : ℕ) (x : Addr q ℓ × Bool) : ℕ :=
  2 * ((x.1.1 : ℕ) * q ^ ℓ + ∑ j : Fin ℓ, (x.1.2 j).val * q ^ (j : ℕ)) + (if x.2 then 1 else 0)

/-- Write the low bits of `code` into the positions `pos` of a bit memory (the other bits are
kept). -/
noncomputable def loadBits {s w : ℕ} (pos : Fin w ↪ Fin s) (code : ℕ) (M : Fin s → Bool) :
    Fin s → Bool := by
  classical
  exact fun p => if h : ∃ t, pos t = p then code.testBit (Classical.choose h : Fin w) else M p

/-- Read a coefficient vector `u ∈ 𝔽_q^K` from a bit memory: `u_r` is the binary number stored at
the positions `outPos (r, 0), …, outPos (r, w − 1)` (least significant first), reduced mod `q`. -/
def readout {q s K w : ℕ} (outPos : Fin K × Fin w ↪ Fin s) (M : Fin s → Bool) : Fin K → ZMod q :=
  fun r => ((∑ t : Fin w, if M (outPos (r, t)) then 2 ^ (t : ℕ) else 0 : ℕ) : ZMod q)

/-! ### Time-charged classical streaming algorithms (upper-bound model) -/

/-- A memory location of an `s`-bit random-access memory: a fixed bit, or the bit at address
`base + (binary number stored at the pointer bits ptr)` (indirect addressing). -/
inductive Loc (s : ℕ) where
  | direct (i : Fin s)
  | ind (base : ℕ) (ptr : List (Fin s))

/-- The address of a location in memory `M`. -/
def Loc.addr {s : ℕ} (M : Fin s → Bool) : Loc s → ℕ
  | .direct i => i
  | .ind base ptr => base + ∑ j : Fin ptr.length, if M (ptr.get j) then 2 ^ (j : ℕ) else 0

/-- The time charged for evaluating a location: `0` for a fixed bit, the pointer length for an
indirect one. -/
def Loc.cost {s : ℕ} : Loc s → ℕ
  | .direct _ => 0
  | .ind _ ptr => ptr.length

/-- Read a location (an out-of-range address reads `false`). -/
def Loc.read {s : ℕ} (M : Fin s → Bool) (l : Loc s) : Bool :=
  if h : l.addr M < s then M ⟨l.addr M, h⟩ else false

/-- Write a location (an out-of-range address leaves the memory unchanged). -/
def Loc.write {s : ℕ} (M : Fin s → Bool) (l : Loc s) (v : Bool) : Fin s → Bool :=
  if h : l.addr M < s then Function.update M ⟨l.addr M, h⟩ v else M

/-- One instruction of a randomized bit-RAM: `d := f(d, a, b)` for an arbitrary Boolean
function `f` of three bits, or `d :=` a fresh fair coin. -/
inductive CInstr (s : ℕ) where
  | gate (f : Bool → Bool → Bool → Bool) (d a b : Loc s)
  | coin (d : Loc s)

/-- The time of one instruction: one unit plus the pointer lengths of its locations. -/
def CInstr.cost {s : ℕ} : CInstr s → ℕ
  | .gate _ d a b => 1 + d.cost + a.cost + b.cost
  | .coin d => 1 + d.cost

/-- Semantics of one instruction on a memory, as a distribution over memories. -/
noncomputable def CInstr.exec {s : ℕ} : CInstr s → (Fin s → Bool) → PMF (Fin s → Bool)
  | .gate f d a b, M => PMF.pure (d.write M (f (d.read M) (a.read M) (b.read M)))
  | .coin d, M => (PMF.uniformOfFintype Bool).map (fun v => d.write M v)

/-- Run a straight-line program on a distribution of memories. -/
noncomputable def runCProg {s : ℕ} (P : List (CInstr s)) (μ : PMF (Fin s → Bool)) :
    PMF (Fin s → Bool) :=
  P.foldl (fun ν ins => ν.bind ins.exec) μ

/-- A one-pass randomized classical streaming algorithm in the time-charged model: an `s`-bit
memory (initially all `false`), an input field `inPos` into which each arriving entry is written
(`entryCode`), an output field `outPos`, and three straight-line programs: preprocessing `pre`
(before any entry), update `upd` (after each entry is written) and postprocessing `post` (after
the stream). -/
structure CStreamAlg (q ℓ : ℕ) where
  s : ℕ
  inW : ℕ
  inPos : Fin inW ↪ Fin s
  outW : ℕ
  outPos : Fin (Kdim q ℓ) × Fin outW ↪ Fin s
  pre : List (CInstr s)
  upd : List (CInstr s)
  post : List (CInstr s)

/-- Space complexity: the number of bits. -/
def CStreamAlg.space {q ℓ : ℕ} (A : CStreamAlg q ℓ) : ℕ := A.s
/-- Preprocessing time. -/
def CStreamAlg.preTime {q ℓ : ℕ} (A : CStreamAlg q ℓ) : ℕ := (A.pre.map CInstr.cost).sum
/-- Update time per entry: writing the entry plus the update program. -/
def CStreamAlg.updTime {q ℓ : ℕ} (A : CStreamAlg q ℓ) : ℕ := A.inW + (A.upd.map CInstr.cost).sum
/-- Postprocessing time. -/
def CStreamAlg.postTime {q ℓ : ℕ} (A : CStreamAlg q ℓ) : ℕ := (A.post.map CInstr.cost).sum

/-- The distribution of the final memory on the stream of `S` in order `σ` (one pass). -/
noncomputable def CStreamAlg.finalDist {q ℓ : ℕ} [Fact q.Prime] (A : CStreamAlg q ℓ)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (σ : StreamOrder q ℓ) : PMF (Fin A.s → Bool) :=
  runCProg A.post ((List.finRange (streamLen q ℓ)).foldl
    (fun μ t => runCProg A.upd (μ.map (loadBits A.inPos (entryCode q ℓ (entryAt S σ t)))))
    (runCProg A.pre (PMF.pure fun _ => false)))

/-- A time-charged one-pass classical algorithm solves `(α, q, ℓ)`-HOPI: on every instance and
every stream order, the output read from `outPos` is an `α`-approximate maximizer with
probability at least `0.99`. -/
def CSolves {q ℓ : ℕ} [Fact q.Prime] (α : ℝ) (A : CStreamAlg q ℓ) : Prop :=
  ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S → ∀ σ : StreamOrder q ℓ,
    (0.99 : ℝ) ≤ ((A.finalDist S σ).toOuterMeasure
      {M | IsApproxMax α S (readout (q := q) A.outPos M)}).toReal

/-! ### One-pass quantum streaming algorithms (p. 4, p. 19, p. 24) -/

/-- Computational basis states of `m` (qu)bits. -/
abbrev QReg (m : ℕ) : Type := Fin m → Bool

/-- Operators (and density matrices) on `m` qubits. -/
abbrev QOp (m : ℕ) : Type := Matrix (QReg m) (QReg m) ℂ

/-- One instruction of a quantum circuit: an arbitrary single-qubit unitary, an arbitrary
two-qubit unitary on two distinct qubits, a computational-basis measurement of one qubit (its
outcome stays as a classical bit in that qubit), or a reset of one qubit to `|0⟩`. -/
inductive QInstr (m : ℕ) where
  | u1 (k : Fin m) (U : Matrix.unitaryGroup Bool ℂ)
  | u2 (j k : Fin m) (hjk : j ≠ k) (U : Matrix.unitaryGroup (Bool × Bool) ℂ)
  | meas (k : Fin m)
  | reset (k : Fin m)

/-- `U` acting on qubit `k`. -/
noncomputable def liftU1 {m : ℕ} (k : Fin m) (U : Matrix Bool Bool ℂ) : QOp m := by
  classical
  exact fun x y => if ∀ i, i ≠ k → x i = y i then U (x k) (y k) else 0

/-- `U` acting on the ordered pair of qubits `(j, k)`. -/
noncomputable def liftU2 {m : ℕ} (j k : Fin m) (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    QOp m := by
  classical
  exact fun x y => if ∀ i, i ≠ j → i ≠ k → x i = y i then U (x j, x k) (y j, y k) else 0

/-- The projector onto qubit `k` being `b`. -/
noncomputable def projBit {m : ℕ} (k : Fin m) (b : Bool) : QOp m := by
  classical
  exact Matrix.diagonal fun x => if x k = b then 1 else 0

/-- Kraus operator `|…v…⟩⟨…b…|` setting qubit `p` from `b` to `v`. -/
noncomputable def setKraus {m : ℕ} (p : Fin m) (v b : Bool) : QOp m := by
  classical
  exact fun x y => if y p = b ∧ x = Function.update y p v then 1 else 0

/-- The channel that sets qubit `p` to `|v⟩` (`∑_b K_b ρ K_b^†`). -/
noncomputable def setBitChan {m : ℕ} (p : Fin m) (v : Bool) (ρ : QOp m) : QOp m :=
  ∑ b : Bool, setKraus p v b * ρ * (setKraus p v b)ᴴ

/-- Semantics of one quantum instruction on a density matrix. -/
noncomputable def QInstr.apply {m : ℕ} : QInstr m → QOp m → QOp m
  | .u1 k U, ρ => liftU1 k (U : Matrix Bool Bool ℂ) * ρ * (liftU1 k (U : Matrix Bool Bool ℂ))ᴴ
  | .u2 j k _ U, ρ => liftU2 j k (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) * ρ *
      (liftU2 j k (U : Matrix (Bool × Bool) (Bool × Bool) ℂ))ᴴ
  | .meas k, ρ => ∑ b : Bool, projBit k b * ρ * projBit k b
  | .reset k, ρ => setBitChan k false ρ

/-- Run a quantum circuit (a list of instructions) on a density matrix. -/
noncomputable def runQProg {m : ℕ} (P : List (QInstr m)) (ρ : QOp m) : QOp m :=
  P.foldl (fun σ ins => ins.apply σ) ρ

/-- Write the low bits of `code` into the (classical) qubits at positions `pos`. -/
noncomputable def loadQ {m w : ℕ} (pos : Fin w ↪ Fin m) (code : ℕ) (ρ : QOp m) : QOp m :=
  (List.finRange w).foldl (fun σ t => setBitChan (pos t) (code.testBit t) σ) ρ

/-- The pure state `|v⟩⟨v|` of an amplitude vector `v` on basis states. -/
noncomputable def pureDM {m : ℕ} (v : QReg m → ℂ) : QOp m :=
  fun x y => v x * star (v y)

/-- The all-zero basis state `|0…0⟩⟨0…0|`. -/
noncomputable def zeroDM (m : ℕ) : QOp m :=
  pureDM fun x => if x = (fun _ => false) then 1 else 0

/-- A one-pass quantum streaming algorithm: `m` qubits (classical bits are qubits that are only
measured and used as controls; space counts both), initially `|0…0⟩`; an input field `inPos`
into which each arriving classical entry is written (`entryCode`), an output field `outPos`, and
three circuits over the gate set `QInstr` (arbitrary one- and two-qubit unitaries,
measurements, resets): preprocessing `pre`, the per-entry update `upd` and postprocessing
`post`. At the end all qubits are measured and the answer `u ∈ 𝔽_q^K` is read from `outPos`. -/
structure QStreamAlg (q ℓ : ℕ) where
  m : ℕ
  inW : ℕ
  inPos : Fin inW ↪ Fin m
  outW : ℕ
  outPos : Fin (Kdim q ℓ) × Fin outW ↪ Fin m
  pre : List (QInstr m)
  upd : List (QInstr m)
  post : List (QInstr m)

/-- Space complexity: the number of (qu)bits. -/
def QStreamAlg.space {q ℓ : ℕ} (A : QStreamAlg q ℓ) : ℕ := A.m
/-- Preprocessing time (number of gates). -/
def QStreamAlg.preTime {q ℓ : ℕ} (A : QStreamAlg q ℓ) : ℕ := A.pre.length
/-- Update time per entry: writing the entry plus the update circuit. -/
def QStreamAlg.updTime {q ℓ : ℕ} (A : QStreamAlg q ℓ) : ℕ := A.inW + A.upd.length
/-- Postprocessing time (number of gates). -/
def QStreamAlg.postTime {q ℓ : ℕ} (A : QStreamAlg q ℓ) : ℕ := A.post.length

/-- The final density matrix after one pass over the stream of `S` in order `σ`. -/
noncomputable def QStreamAlg.finalState {q ℓ : ℕ} [Fact q.Prime] (A : QStreamAlg q ℓ)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (σ : StreamOrder q ℓ) : QOp A.m :=
  runQProg A.post ((List.finRange (streamLen q ℓ)).foldl
    (fun ρ t => runQProg A.upd (loadQ A.inPos (entryCode q ℓ (entryAt S σ t)) ρ))
    (runQProg A.pre (zeroDM A.m)))

/-- A one-pass quantum streaming algorithm solves `(α, q, ℓ)`-HOPI (Problem 1.4): on every
instance and every stream order, measuring all qubits of the final state gives an outcome whose
`outPos` field is an `α`-approximate maximizer with probability at least `0.99`. -/
noncomputable def QSolves {q ℓ : ℕ} [Fact q.Prime] (α : ℝ) (A : QStreamAlg q ℓ) : Prop :=
  ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S → ∀ σ : StreamOrder q ℓ,
    (0.99 : ℝ) ≤ ∑ x : QReg A.m, by classical exact
      (if IsApproxMax α S (readout (q := q) A.outPos x) then ((A.finalState S σ) x x).re else 0)

end StreamDQI


