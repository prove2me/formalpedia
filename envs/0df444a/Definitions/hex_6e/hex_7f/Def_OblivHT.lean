-- Prove2me | Definitions.hex_6e.hex_7f.Def_OblivHT
-- name    : OblivHT
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:58:00.049451+00:00
-- url     : https://prove2.me/theorems/6e7f3703-2dd7-536d-8473-cd386570a8e0
-- title:
--   Oblivious hash tables for shuffled inputs (Functionality 4.7)
-- statement:
--   The hash-table interface and security experiment of OptORAMa, Functionality 4.7, on machines of the `OblivRAM` model (published with the companion ORAM mission).
--
--   1. An **element** is a pair $(k,v)$ of words or a dummy; an array of $n$ elements occupies cells $[0,3n)$, element $i$ in cells $3i,3i+1,3i+2$ as $(1,k,v)$, a dummy as $(0,0,0)$.
--   2. Commands are written into registers $0,1,2$: Build $=(0,0,0)$ on the input array in $[0,3n)$; Lookup $k=(1,k,1)$ and Lookup $\bot=(1,0,0)$, answered "found register 1" if register 0 equals $1$ after halting and "not found" otherwise; Extract $=(2,0,0)$, after which the output array is read from $[0,3n)$.
--   3. An **adversary** consists of an input array $I$ and an adaptive lookup strategy; it is **valid** if the real keys of $I$ are distinct and no real key is looked up twice.
--   4. **Real experiment**: a uniformly random oracle, a secret uniform permutation $\pi$; Build on $I\circ\pi$, $T$ lookups, Extract; outcome = (build trace, lookup history, extracted array, extract trace), or `none` on fuel exhaustion.
--   5. **Ideal experiment**: answers are the true values in $I$; the extracted array is $I$ with the looked-up elements replaced by dummies, composed with a fresh uniform permutation; all traces come from a simulator that sees only $T$.
--   6. `HTSecure n M f ε`: one simulator makes real and ideal $\varepsilon$-close in statistical distance for every valid adversary and every $T$. `HTCost n M f Cb Cl Ce`: in every completed real run (any oracle, permutation, coins, adversary) Build costs $\le C_b$, each Lookup $\le C_l$ and Extract $\le C_e$ memory accesses.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Functionality 4.7 (F_HT), Section 4.5, with the shuffled-input assumption of Theorems 4.14, 8.6, 8.8

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM

/-!
# Oblivious hash tables for shuffled inputs (OptORAMa, eprint 2018/892, Functionality 4.7)

Machines are `OblivRAM.Machine`s (IO model, `K + 3` registers, random oracle). A hash table of
capacity `n` stores elements `Option (key × value)` (`none` = dummy), each one word each.
Memory layout of an array of `n` elements: element `i` occupies cells `3i, 3i+1, 3i+2` holding
`(isReal, key, value)`; a dummy is three zero words (`isReal = 1` marks a real element, so
`w ≥ 1` is needed for the encoding to be faithful).

Commands, written into registers `0,1,2` before the machine runs until `halt`:
* `Build`   = `(0, 0, 0)`; the input array is in cells `[0, 3n)` (other cells zero).
* `Lookup k` = `(1, k, 1)`, `Lookup ⊥` = `(1, 0, 0)`; the answer is `some (reg 1)` if
  `reg 0 = 1` after `halt`, else `none`.
* `Extract` = `(2, 0, 0)`; the output array is read from cells `[0, 3n)` after `halt`.

Experiment (paper's input assumption and non-recurrent lookups): the adversary fixes an input
array `I` with distinct real keys; the challenger applies a secret uniformly random
permutation `π` and runs `Build` on `I ∘ π`; the adversary adaptively issues `T` lookups (never
the same real key twice), seeing answers and traces; then `Extract` runs.
Ideal: lookup answers come from `I`; `Extract` outputs `I'` (looked-up elements replaced by
dummies) composed with a fresh uniform permutation; all traces come from a simulator that
sees only `T` (and the public `n`). Security = `ε`-closeness of the joint outcome
(build trace, lookup history, extract output, extract trace), `none` = fuel exhausted.
-/

namespace OblivHT

open OblivRAM

variable {w K n : ℕ}

abbrev Elem (w : ℕ) := Option (Word w × Word w)

def encElem : Elem w → Fin 3 → Word w
  | none => fun _ => Word.zero w
  | some (k, v) => ![Word.ofNat w 1, k, v]

def decElem (x : Fin 3 → Word w) : Elem w :=
  if x 0 = Word.ofNat w 1 then some (x 1, x 2) else none

/-- Memory holding the array `I` in cells `[0, 3n)`, zero elsewhere. -/
def loadArr (I : Fin n → Elem w) : Mem w := fun a =>
  if h : a < 3 * n then
    encElem (I ⟨a / 3, by omega⟩) ⟨a % 3, Nat.mod_lt a (by norm_num)⟩
  else Word.zero w

/-- The array stored in cells `[0, 3n)`. -/
def readArr (n : ℕ) (mem : Mem w) : Fin n → Elem w :=
  fun i => decElem fun j => mem (3 * i + j)

def DistinctKeys (I : Fin n → Elem w) : Prop :=
  ∀ i j (k v v' : Word w), I i = some (k, v) → I j = some (k, v') → i = j

def buildCmd : Fin 3 → Word w := fun _ => Word.zero w
def extractCmd : Fin 3 → Word w := ![Word.ofNat w 2, Word.zero w, Word.zero w]
def lookupCmd : Option (Word w) → Fin 3 → Word w
  | none => ![Word.ofNat w 1, Word.zero w, Word.zero w]
  | some k => ![Word.ofNat w 1, k, Word.ofNat w 1]

def answer (r : Regs w K) : Option (Word w) :=
  if r 0 = Word.ofNat w 1 then some (r 1) else none

/-- Lookup history: answers and traces, oldest first. -/
abbrev LHist (w : ℕ) := List (Option (Word w) × Trace)

/-- Adversary: the input array and an adaptive lookup strategy (`none` = `Lookup ⊥`). -/
structure Adversary (w n : ℕ) where
  input : Fin n → Elem w
  next : LHist w → Option (Word w)

/-- Keys queried before history `h` (the adversary is deterministic). -/
def queried (a : Adversary w n) (h : LHist w) : List (Option (Word w)) :=
  (List.range h.length).map fun i => a.next (h.take i)

/-- Valid adversary: distinct real input keys, and no real key is looked up twice. -/
def Valid (a : Adversary w n) : Prop :=
  DistinctKeys a.input ∧ ∀ h k, a.next h = some k → some k ∉ queried a h

/-- Outcome: build trace, lookup history, extract output, extract trace. -/
abbrev Outcome (w n : ℕ) := Trace × LHist w × (Fin n → Elem w) × Trace

noncomputable def realLookups (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : Adversary w n) : ℕ → Regs w K → Mem w → LHist w →
      PMF (Option (Regs w K × Mem w × LHist w))
  | 0, r, mem, h => PMF.pure (some (r, mem, h))
  | T + 1, r, mem, h =>
    (M.run O fuel (setIn r (lookupCmd (a.next h))) mem).bind fun
      | none => PMF.pure none
      | some (r', mem', tr) => realLookups M fuel O a T r' mem' (h ++ [(answer r', tr)])

/-- Real experiment with a fixed oracle `O` and input permutation `π`. -/
noncomputable def realWith (M : Machine w K) (fuel : ℕ) (O : Oracle w) (a : Adversary w n)
    (T : ℕ) (π : Equiv.Perm (Fin n)) : PMF (Option (Outcome w n)) :=
  (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (a.input ∘ π))).bind fun
    | none => PMF.pure none
    | some (r1, m1, tb) =>
      (realLookups M fuel O a T r1 m1 []).bind fun
        | none => PMF.pure none
        | some (r2, m2, h) =>
          (M.run O fuel (setIn r2 extractCmd) m2).map fun
            | none => none
            | some (_, m3, te) => some (tb, h, readArr n m3, te)

/-- Real experiment: uniformly random oracle and secret uniformly random input order. -/
noncomputable def realExp (M : Machine w K) (fuel : ℕ) (a : Adversary w n) (T : ℕ) :
    PMF (Option (Outcome w n)) :=
  (PMF.uniformOfFintype (Oracle w)).bind fun O =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π => realWith M fuel O a T π

/-- Functionality answer to `Lookup k` on input `I`. -/
noncomputable def idealAnswer (I : Fin n → Elem w) : Option (Word w) → Option (Word w)
  | none => none
  | some k => by
    classical
    exact if h : ∃ i v, I i = some (k, v) then some (Classical.choose (Classical.choose_spec h))
      else none

/-- Ideal lookup history with simulated traces `S` (`S 0` is the build trace). -/
noncomputable def idealLookups (a : Adversary w n) (S : ℕ → Trace) : ℕ → LHist w → LHist w
  | 0, h => h
  | T + 1, h => idealLookups a S T (h ++ [(idealAnswer a.input (a.next h), S (h.length + 1))])

/-- Input with the looked-up elements replaced by dummies. -/
noncomputable def unvisited (I : Fin n → Elem w) (Q : List (Option (Word w))) : Fin n → Elem w :=
  by
    classical
    exact fun i => match I i with
      | none => none
      | some (k, v) => if some k ∈ Q then none else some (k, v)

/-- Ideal experiment for a simulator `Sim T : PMF (List Trace)` (`T + 2` traces: build,
`T` lookups, extract). -/
noncomputable def idealExp (Sim : ℕ → PMF (List Trace)) (a : Adversary w n) (T : ℕ) :
    PMF (Option (Outcome w n)) :=
  (Sim T).bind fun S =>
    let S' : ℕ → Trace := fun i => S.getD i []
    let h := idealLookups a S' T []
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ =>
      some (S' 0, h, unvisited a.input (queried a h) ∘ σ, S' (T + 1))

/-- Statistical security with error `ε` (independent of the number of lookups). -/
def HTSecure (n : ℕ) (M : Machine w K) (fuel : ℕ) (ε : ℝ) : Prop :=
  ∃ Sim : ℕ → PMF (List Trace), ∀ (a : Adversary w n) (T : ℕ), Valid a →
    OblivRAM.Close (realExp M fuel a T) (idealExp Sim a T) ε

/-- Cost: in every possible real run (any oracle, order, coins, adversary), `Build` makes at
most `Cb`, each `Lookup` at most `Cl` and `Extract` at most `Ce` memory accesses. -/
def HTCost (n : ℕ) (M : Machine w K) (fuel : ℕ) (Cb Cl Ce : ℝ) : Prop :=
  ∀ (O : Oracle w) (a : Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n))
    (x : Outcome w n), some x ∈ (realWith M fuel O a T π).support →
      (x.1.length : ℝ) ≤ Cb ∧ (∀ p ∈ x.2.1, (p.2.length : ℝ) ≤ Cl) ∧
      (x.2.2.2.length : ℝ) ≤ Ce

end OblivHT


