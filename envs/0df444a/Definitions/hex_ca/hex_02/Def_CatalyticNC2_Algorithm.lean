-- Prove2me | Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
-- name    : CatalyticNC2_Algorithm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:47:50.693592+00:00
-- url     : https://prove2.me/theorems/ca0266b5-bc10-5b29-adbc-4c0cd13bac81
-- title:
--   The catalytic circuit-evaluation algorithm on abstract memory: matrix words and slab operators
-- statement:
--   This file instantiates the abstract slab recursion for an explicit circuit. It is the mathematical description of the algorithm of the main tradeoff theorem, with memory given by vectors and tables instead of a tape.
--
--   Fix a circuit $C$ with $G$ gates, an input $x$ and a slab depth $b$. Put $d=b+1$, $w=2^{b+1}-1$ and $W=2^b$, and number the $W$ stack states in some fixed way.
--
--   1. **Gate vectors.** A vector $h\in\mathbb{F}_2^{G}$ assigns a bit to every gate; a gate number outside the gate list has bit $0$. The vector of round $t$ gives each gate the bit it holds after round $t$ of the synchronous simulation.
--
--   2. **Matrix words.** For a gate $v$ and a vector $h$, the word of $v$ has $w$ matrices of size $W\times W$ over $\mathbb{F}_2$: position $i<2^b$ carries the transition matrix of leaf $i$ of the depth-$b$ unfolding of $v$, selected by the bit that $h$ gives to the gate read by that leaf; the remaining $2^b-1$ positions carry identity matrices.
--
--   3. **Cells.** The content of a buffer or a bank is a pair: a bit for every gate, and for every gate a family of mask tables indexed by sets of positions.
--
--   4. **Slab operators.** Let $Y$ be the content of the bank below and $v$ the content of the shared buffer. Below the top level, the level-$j$ operator returns, for every gate, the vector $A^{(j)}$ of pivot operators of that gate's word, with masks from $Y$ and matrices selected by the gate bits of $v$. At the top level $d$ it returns, for every gate, one bit: the top-level operator of that gate's word, read at the cut states that put the empty stack $0^b$ at every cut except the last and the state $10^{b-1}$ at the last cut.
--
--   All gates are treated in lockstep: one operator acts on the banks of every gate at once, around a single source call.
--
--   **Formalization Note** The numbering of the stack states is an arbitrary fixed bijection; nothing depends on which one. The cyclic orders used by the pivot operators are a parameter.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8 to 9, proof of Theorem 1, paragraphs "Depth-b slabs as ordered branching programs" and "Recursive slab oracles and accounting"

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion

namespace CatalyticNC2

open Finset

/-- A numbering of the `2 ^ b` states (stacks padded to `b` bits). -/
noncomputable def stateEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The bit of gate `g` in a vector of gate values over `𝔽₂` (`false` for a gate
number beyond the gate list). -/
def vecBit {G : ℕ} (h : Fin G → ZMod 2) (g : ℕ) : Bool :=
  if hg : g < G then decide (h ⟨g, hg⟩ = 1) else false

/-- The vector over `𝔽₂` of the bits held by the gates after round `t`. -/
def roundVec (C : Circuit) (x : List Bool) (t : ℕ) : Fin C.length → ZMod 2 :=
  fun g => if C.round x t g.val then 1 else 0

/-- The matrix word of gate `v` for a slab of depth `b`, as a function of the
vector `h` of gate values at the bottom of the slab. It has `2 ^ (b+1) - 1`
positions. Position `i < 2 ^ b` carries the transition matrix of leaf `i` of the
depth-`b` unfolding of `v`, selected by the bit that `h` gives to the gate read by
that leaf; the remaining positions carry identity matrices. -/
noncomputable def wordMatrix (C : Circuit) (x : List Bool) (b v : ℕ)
    (h : Fin C.length → ZMod 2) (i : Fin (2 ^ (b + 1) - 1)) :
    Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) (ZMod 2) :=
  if i.val < 2 ^ b then
    Matrix.reindex (stateEquiv b) (stateEquiv b)
      (slabMatrix (slabOp C x b v) b i.val (vecBit h (slabGate C b v i.val)))
  else 1

/-- The content of one buffer or one bank: a bit for every gate (used by
buffers) and, for every gate, a family of mask tables (used by interior banks). -/
abbrev Cell (G b : ℕ) : Type :=
  (Fin G → ZMod 2) × (Fin G → Finset (Fin (2 ^ (b + 1) - 1)) → Table (2 ^ (b + 1) - 1) (2 ^ b))

/-- The cut states at which the top-level table is read: the empty stack `0^b` at
every cut except the last, and the state `10^(b-1)` at the last cut. -/
noncomputable def readoutStates (b : ℕ) : CutStates (2 ^ (b + 1) - 1) (2 ^ b) :=
  fun c => if c = Fin.last _ then stateEquiv b (fun k => decide (k.val = 0))
    else stateEquiv b (fun _ => false)

/-- The level-`j` operator of a slab, acting on all gates in lockstep. `Y` is the
content of the bank below and `v` the content of the shared buffer. Below the top
level `b + 1` the result is, for every gate, the vector of level-`j` operators of
that gate's matrix word. At the top level the result is, for every gate, the
single entry of the top-level operator read at `readoutStates`. -/
noncomputable def algOp (C : Circuit) (x : List Bool) (b : ℕ)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
    (j : ℕ) (Y v : Cell C.length b) : Cell C.length b :=
  if j = b + 1 then
    (fun g => levelOp (wordMatrix C x b g.val) ord (b + 1) (Y.2 g) v.1 univ (readoutStates b), 0)
  else
    (0, fun g => levelOp (wordMatrix C x b g.val) ord j (Y.2 g) v.1)

end CatalyticNC2


