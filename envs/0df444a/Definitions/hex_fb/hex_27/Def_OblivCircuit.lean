-- Prove2me | Definitions.hex_fb.hex_27.Def_OblivCircuit
-- name    : OblivCircuit
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:57:30.621328+00:00
-- url     : https://prove2.me/theorems/fb27b543-5739-5079-8873-2ccc56779cfc
-- title:
--   Oblivious circuits over machine words (IO cost model)
-- statement:
--   The circuit model shared by every statement of the mission: deterministic or randomized **data-oblivious** algorithms whose cost is the number of memory-word accesses.
--
--   1. A **word** of width $w$ is an element of $\{0,\dots,2^w-1\}$; a **record** of $s$ words is a map $\{0,\dots,s-1\}\to$ words. **Memory** is a map $\mathbb N\to$ words.
--   2. A **gate** $g$ consists of an arity $k$, pairwise distinct addresses $a_0,\dots,a_{k-1}\in\mathbb N$, a sample size $m\ge1$ and an arbitrary function $f:\text{words}^k\times\{0,\dots,m-1\}\to\text{words}^k$. Applied to memory $M$ with random value $\rho$, it yields $M'$ with $M'(a_i)=f(M(a_0),\dots,M(a_{k-1}),\rho)_i$ and $M'(a)=M(a)$ for every other address.
--   3. A **circuit** is a finite list of gates applied in order. Its **tape** is the product of the gates' sample sets; `run c t M` applies the gates with the values of the tape $t$. The **cost** is $\sum_g k_g$. `MaxArity c K` says every gate touches at most $K$ cells, `Deterministic c` that every $m_g=1$, `MaxSample c M` that every $m_g\le M$; `prob` and `uprob` are uniform probabilities over the tape and over a finite type.
--   4. `loadRecs x` is the memory holding records $x_0,\dots,x_{n-1}$ row by row (word $j$ of record $i$ at address $si+j$) and $0$ elsewhere; `readRecs w s n base M` reads $n$ records of $s$ words starting at address `base`.
--
--   Since the addresses touched by every gate are fixed when the circuit is built, the memory access pattern depends only on the circuit: circuits are oblivious by construction.
--
--   **Formalization Note** This is an IO (cell-probe) model with a cache of $K$ words: local computation inside a gate is free and arbitrary, only cell accesses are counted. Upper bounds in this model are formally weaker than word-RAM upper bounds with unit-cost standard instructions.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Sections 2 and 5 (balls-and-bins / word-RAM model); model of Larsen–Nielsen CRYPTO 2018

import Mathlib

/-!
# Oblivious circuits over machine words (cost = memory-word accesses)

A shared model for deterministic and randomized *data-oblivious* algorithms in the style of
OptORAMa (Asharov, Komargodski, Lin, Nayak, Peserico, Shi, eprint 2018/892).

* Memory is an infinite array of `w`-bit words, `ℕ → Word w`, initialised to `0` outside the
  input.
* A circuit is a list of **gates**, fixed before the input is seen. A gate touches a fixed list of
  `k` pairwise distinct cells: it reads them, draws one uniformly random value `ρ ∈ Fin m`
  (`m = 1`: no randomness), and writes back an *arbitrary* function of the contents and of `ρ`.
  Local computation is free; a gate costs `k` (one read-and-write access per touched cell).
  The number `k` of cells a gate may touch plays the role of the number of CPU registers, so the
  theorems bound it by an absolute constant (`MaxArity`).
* Since the cells touched by every gate are fixed in advance, the sequence of memory accesses of
  a circuit depends only on the circuit (i.e. only on the public parameters it was built from):
  circuits are oblivious by construction, for deterministic and for randomized circuits alike.
* Randomness: the random draws of all gates form a **tape**, a finite type; probabilities are
  uniform averages over tapes (`Circuit.prob`).
* Arrays of `n` records of `s` words each are stored row by row: word `j` of record `i` is at
  address `s * i + j` (`loadRecs`, `readRecs`).
-/

namespace OblivCircuit

/-- A machine word of `w` bits. -/
abbrev Word (w : ℕ) := Fin (2 ^ w)

/-- The zero word. -/
def Word.zero (w : ℕ) : Word w := ⟨0, Nat.two_pow_pos w⟩

/-- A record of `s` words. -/
abbrev Rec (w s : ℕ) := Fin s → Word w

/-- A gate over cell contents `W`: it touches the `k` pairwise distinct cells `addr 0, …,
addr (k-1)`, draws `ρ` uniformly from `Fin m` (`0 < m`), and writes `f (contents) ρ` back. -/
structure Gate (W : Type) where
  k : ℕ
  addr : Fin k → ℕ
  addr_inj : Function.Injective addr
  m : ℕ
  m_pos : 0 < m
  f : (Fin k → W) → Fin m → (Fin k → W)

/-- An oblivious circuit: a list of gates applied in order. -/
abbrev Circuit (W : Type) := List (Gate W)

namespace Gate

variable {W : Type}

/-- Apply a gate to a memory with random value `ρ`. Cells not touched by the gate keep their
contents. -/
noncomputable def apply (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) : ℕ → W := by
  classical
  exact fun a =>
    if h : ∃ i, g.addr i = a then g.f (fun i => mem (g.addr i)) ρ (Classical.choose h)
    else mem a

end Gate

namespace Circuit

variable {W : Type}

/-- The random tape of a circuit: one value of `Fin g.m` per gate `g`. -/
def Tape : Circuit W → Type
  | [] => PUnit
  | g :: c => Fin g.m × Tape c

/-- The tape is a finite type. -/
instance instFintypeTape : (c : Circuit W) → Fintype (Tape c)
  | [] => inferInstanceAs (Fintype PUnit)
  | g :: c => @instFintypeProd (Fin g.m) (Tape c) _ (instFintypeTape c)

/-- Run a circuit on an initial memory, with a fixed tape. -/
noncomputable def run : (c : Circuit W) → Tape c → (ℕ → W) → (ℕ → W)
  | [], _, mem => mem
  | g :: c, t, mem => run c t.2 (g.apply mem t.1)

/-- The cost: the total number of cell accesses, `∑ k` over all gates. -/
def cost (c : Circuit W) : ℕ := (c.map Gate.k).sum

/-- Every gate touches at most `K` cells (the CPU has at most `K` word registers). -/
def MaxArity (c : Circuit W) (K : ℕ) : Prop := ∀ g ∈ c, g.k ≤ K

/-- No gate uses randomness. -/
def Deterministic (c : Circuit W) : Prop := ∀ g ∈ c, g.m = 1

/-- Every random draw is from a set of size at most `M` (e.g. `M = 2 ^ w`: one random word). -/
def MaxSample (c : Circuit W) (M : ℕ) : Prop := ∀ g ∈ c, g.m ≤ M

/-- Probability of an event over a uniformly random tape. -/
noncomputable def prob (c : Circuit W) (E : Tape c → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card (Tape c) : ℝ)

end Circuit

/-- Probability of an event under the uniform distribution on a finite type (`0` if the type is
empty). -/
noncomputable def uprob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Memory holding the records `x 0, …, x (n-1)` (of `s` words each) at addresses
`0, …, s*n - 1` (word `j` of record `i` at address `s * i + j`) and `0` elsewhere. -/
def loadRecs {w s n : ℕ} (x : Fin n → Rec w s) : ℕ → Word w := fun a =>
  if h : a < s * n then
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    x ⟨a / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact h)⟩
      ⟨a % s, Nat.mod_lt a hs⟩
  else Word.zero w

/-- Read `n` records of `s` words starting at address `base`. -/
def readRecs (w s n base : ℕ) (mem : ℕ → Word w) : Fin n → Rec w s :=
  fun i j => mem (base + s * i + j)

end OblivCircuit


