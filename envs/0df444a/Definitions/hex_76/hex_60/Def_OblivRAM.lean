-- Prove2me | Definitions.hex_76.hex_60.Def_OblivRAM
-- name    : OblivRAM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:57:31.605568+00:00
-- url     : https://prove2.me/theorems/76606d14-1d45-5f10-b5d8-bf678a398986
-- title:
--   Oblivious RAM machines in the IO cost model (random oracle, PRF reduction)
-- statement:
--   The machine model and ORAM security experiments shared by the OptORAMa ORAM and hash-table missions.
--
--   1. A **word** is an element of $\{0,\dots,2^w-1\}$. Memory is a map $\mathbb N\to$ words, initially zero. A **machine** with parameter $K$ has $K+3$ word registers and an arbitrary step function from the register file to one operation: $\mathsf{read}(a,\mathit{next})$, $\mathsf{write}(a,v,r')$ (addresses may depend on the registers), $\mathsf{sample}(m,\mathit{next})$ drawing a uniform element of $\{0,\dots,m-1\}$ for any $m\ge1$, $\mathsf{query}(x,\mathit{next})$ evaluating a private function $O:\mathrm{Word}^3\to\mathrm{Word}$, and $\mathsf{halt}$. Local computation is free.
--   2. $\mathrm{run}^f_O(r,\mathit{mem})$ is the distribution of (final registers, final memory, trace) after at most $f$ operations, or `none` if the machine has not halted; the **trace** lists $(\text{isWrite},\text{address})$ of the memory operations, and the **cost** is its length.
--   3. An ORAM access writes the request $(\mathrm{op},\mathrm{addr},\mathrm{data})$, $\mathrm{addr}<N$, into registers $0,1,2$ and runs the machine; the answer is register $0$. Registers and memory persist between accesses.
--   4. An adaptive adversary maps the history of (answer, trace) pairs to the next request. The **real** experiment draws a uniformly random oracle; the **ideal** experiment answers from an array $D$ of $N$ words (old value returned, data stored on writes) and takes traces from a simulator that sees only the number of accesses $T$.
--   5. `Close p q ε`: $|p(E)-q(E)|\le\varepsilon$ for all events $E$. `StatSecure N M f ε`: one simulator makes real and ideal $\varepsilon(T)$-close for every adversary and every $T$. `CostBound N M f C S`: every completed real history of $T$ accesses, for every oracle and every coin outcome, has total trace length $\le C(T)$ and touches only addresses $<S$.
--   6. PRF instantiation: `realExpPRF F` replaces the oracle by $F(k)$ for a uniform key $k$; `prfAdv F D` is the distinguishing advantage of $D$ between $F(k)$ and a uniform function; `red M f A T E` is the fixed reduction that runs $M$ with the given oracle against $A$ for $T$ accesses and outputs whether the history lies in $E$.
--
--   This is the IO (cell-probe) cost model in which the Larsen–Nielsen $\Omega(\log N)$ ORAM lower bound holds. A write is answered with the old value (the paper's Functionality 3.4 answers with the new data; the conventions differ by a trivial wrapper).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Sections 2–3 (word-RAM/IO model, Definition 3.3 obliviousness, Functionality 3.4 F_ORAM), Section 9; model of Larsen–Nielsen CRYPTO 2018

import Mathlib

/-!
# Oblivious RAM machines (OptORAMa, eprint 2018/892, §3 / §9) — IO model

A *machine* is a CPU with `K + 3` private registers of `w` bits and a step function that
maps the register file to one operation. Local computation is free (the step function is
arbitrary); the CPU keeps no other state. Memory is `ℕ → Word w`, all zero initially.

Operations: `read a` / `write a v` touch memory cell `a` (the address may depend on the
registers: data-dependent addressing is allowed, obliviousness is a *property*);
`sample m` draws `Fin m` uniformly; `query x` evaluates the private random function
(random oracle) on three words (in the PRF instantiation: a PRF with a key held inside
the CPU); `halt` ends the current access.

The adversary observes, for each access, the *trace*: the list of `(isWrite, address)` of
all memory operations, in order. Cost = trace length (number of word accesses).

ORAM access `t`: registers `0,1,2` are overwritten with the request
`(op, addr, data)`; the machine runs until `halt`; the answer is register `0`.
Registers otherwise persist between accesses, as does memory.
The ideal functionality keeps `D : Fin N → Word w` (initially zero) and answers each
request with the *old* value `D addr`, writing `data` if `op` is a write (paper,
Functionality 3.4, answers a write with the new data; the conventions differ by a trivial wrapper).

Security (`StatSecure`): for every adaptive adversary (a deterministic function of the
history of answers and traces — w.l.o.g. for statistical security) and every number of
accesses `T`, the real history (oracle uniformly random) is `ε T`-close in statistical
distance to the ideal history, where the ideal answers come from the functionality and the
traces from a simulator that sees only `T`. Statistical distance is expressed as
`∀ E, |P(E) - Q(E)| ≤ ε`; correctness is included (ideal answers are always correct) and
running out of fuel is the outcome `none`.
-/

namespace OblivRAM

abbrev Word (w : ℕ) := Fin (2 ^ w)
abbrev Regs (w K : ℕ) := Fin (K + 3) → Word w
abbrev Mem (w : ℕ) := ℕ → Word w
/-- Private random function: three words in, one word out. -/
abbrev Oracle (w : ℕ) := (Fin 3 → Word w) → Word w
/-- Observable memory events: `(isWrite, address)`. -/
abbrev Trace := List (Bool × ℕ)

def Word.zero (w : ℕ) : Word w := ⟨0, Nat.two_pow_pos w⟩
def Word.ofNat (w a : ℕ) : Word w := ⟨a % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

inductive Op (w K : ℕ) where
  | read (addr : ℕ) (next : Word w → Regs w K)
  | write (addr : ℕ) (val : Word w) (next : Regs w K)
  | sample (m : ℕ) (hm : 0 < m) (next : Fin m → Regs w K)
  | query (x : Fin 3 → Word w) (next : Word w → Regs w K)
  | halt

structure Machine (w K : ℕ) where
  step : Regs w K → Op w K

namespace Machine
variable {w K : ℕ}

/-- Run until `halt`, with at most `fuel` operations; `none` if fuel runs out.
Returns final registers, memory and the trace. -/
noncomputable def run (M : Machine w K) (O : Oracle w) :
    ℕ → Regs w K → Mem w → PMF (Option (Regs w K × Mem w × Trace))
  | 0, _, _ => PMF.pure none
  | f + 1, r, mem =>
    match M.step r with
    | .halt => PMF.pure (some (r, mem, []))
    | .read a nx =>
        (M.run O f (nx (mem a)) mem).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2))
    | .write a v nx =>
        (M.run O f nx (Function.update mem a v)).map
          (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2))
    | .sample m hm nx =>
        haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (PMF.uniformOfFintype (Fin m)).bind fun i => M.run O f (nx i) mem
    | .query x nx => M.run O f (nx (O x)) mem

end Machine

/-- An ORAM request on `N` logical words. -/
structure Req (w N : ℕ) where
  isWrite : Bool
  addr : Fin N
  data : Word w

def Req.encode {w N : ℕ} (q : Req w N) : Fin 3 → Word w :=
  ![Word.ofNat w (if q.isWrite then 1 else 0), Word.ofNat w q.addr, q.data]

/-- Overwrite registers `0,1,2` with `x`. -/
def setIn {w K : ℕ} (r : Regs w K) (x : Fin 3 → Word w) : Regs w K :=
  fun i => if h : (i : ℕ) < 3 then x ⟨i, h⟩ else r i

/-- History: answers and traces of the accesses so far, oldest first. -/
abbrev Hist (w : ℕ) := List (Word w × Trace)

/-- Adaptive adversary: next request as a function of the history. -/
abbrev Adversary (w N : ℕ) := Hist w → Req w N

/-- Real execution of `T` more accesses. -/
noncomputable def realRun {w K N : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ℕ → Regs w K → Mem w → Hist w → PMF (Option (Hist w))
  | 0, _, _, h => PMF.pure (some h)
  | T + 1, r, mem, h =>
    (M.run O fuel (setIn r (A h).encode) mem).bind fun
      | none => PMF.pure none
      | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)])

/-- Real experiment: uniformly random oracle, zero registers and memory. -/
noncomputable def realExp {w K N : ℕ} (M : Machine w K) (fuel : ℕ) (A : Adversary w N)
    (T : ℕ) : PMF (Option (Hist w)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []

/-- Ideal history: functionality answers, traces `S i` supplied by the simulator. -/
def idealRun {w N : ℕ} (A : Adversary w N) (S : ℕ → Trace) :
    ℕ → (Fin N → Word w) → Hist w → Hist w
  | 0, _, h => h
  | T + 1, D, h =>
    let q := A h
    idealRun A S T (if q.isWrite then Function.update D q.addr q.data else D)
      (h ++ [(D q.addr, S h.length)])

/-- Ideal experiment for a simulator `Sim : (T : ℕ) → PMF (List Trace)`. -/
noncomputable def idealExp {w N : ℕ} (Sim : ℕ → PMF (List Trace)) (A : Adversary w N)
    (T : ℕ) : PMF (Option (Hist w)) :=
  (Sim T).map fun S => some (idealRun A (fun i => S.getD i []) T (fun _ => Word.zero w) [])

/-- `p` and `q` are `ε`-close in statistical distance. -/
def Close {α : Type*} (p q : PMF α) (ε : ℝ) : Prop :=
  ∀ E : Set α, |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| ≤ ε

/-- Statistical ORAM security with error `ε T` after `T` accesses (random-oracle model). -/
def StatSecure {w K : ℕ} (N : ℕ) (M : Machine w K) (fuel : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ Sim : ℕ → PMF (List Trace), ∀ (A : Adversary w N) (T : ℕ),
    Close (realExp M fuel A T) (idealExp Sim A T) (ε T)

/-- Every possible real history of `T` accesses (any oracle, any coins) has total trace
length at most `C T` and touches only addresses `< S`. -/
def CostBound {w K : ℕ} (N : ℕ) (M : Machine w K) (fuel : ℕ) (C : ℕ → ℝ) (S : ℕ) : Prop :=
  ∀ (O : Oracle w) (A : Adversary w N) (T : ℕ) (h : Hist w),
    some h ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support →
      ((h.map fun x => x.2.length).sum : ℝ) ≤ C T ∧ ∀ x ∈ h, ∀ e ∈ x.2, e.2 < S

/-! ### PRF instantiation -/

/-- Real experiment with the oracle replaced by `F k` for a uniformly random key `k`
(the key is held inside the CPU). -/
noncomputable def realExpPRF {w K N : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → Oracle w) (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ) :
    PMF (Option (Hist w)) :=
  (PMF.uniformOfFintype Key).bind fun k =>
    realRun M fuel (F k) A T (fun _ => Word.zero w) (fun _ => Word.zero w) []

/-- Probability that a (randomized, oracle-aided) distinguisher outputs `true`. -/
noncomputable def accept (p : PMF Bool) : ℝ := (p true).toReal

/-- PRF advantage of a distinguisher `D` (given oracle access to an `Oracle w`):
`|Pr_k[D(F k) = 1] - Pr_O[D(O) = 1]|`, `O` a uniformly random function. -/
noncomputable def prfAdv {w : ℕ} {Key : Type} [Fintype Key] [Nonempty Key]
    (F : Key → Oracle w) (D : Oracle w → PMF Bool) : ℝ :=
  |accept ((PMF.uniformOfFintype Key).bind fun k => D (F k))
    - accept ((PMF.uniformOfFintype (Oracle w)).bind D)|

/-- The fixed black-box reduction: given oracle `O`, run the ORAM `M` (with oracle `O`)
against the adversary `A` for `T` accesses and output whether the history lies in `E`.
It is defined from `M, A, T, E` only — before any PRF is fixed — and queries `O` exactly
when `M` does. -/
noncomputable def red {w K N : ℕ} (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (E : Set (Option (Hist w))) (O : Oracle w) : PMF Bool := by
  classical
  exact (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).map
    fun h => decide (h ∈ E)

end OblivRAM


