-- Prove2me | Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
-- name    : CatalyticNC2_Slab
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T08:26:59.49581+00:00
-- url     : https://prove2.me/theorems/815f68b9-4d04-5d34-bfbf-e43f9e28c9d2
-- title:
--   A depth-$b$ slab of a circuit as a formula, a stack machine and transition matrices
-- statement:
--   This file defines the objects of the slab construction: the formula obtained by unfolding a gate through $b$ rounds, its depth-first stack evaluation, and the transition matrices of that evaluation.
--
--   1. **Complete binary formulas.** A formula of depth $b$ has nodes $(j,m)$ at heights $j=0,\dots,b$ with $0\le m<2^{b-j}$. The $2^b$ nodes at height $0$ are the leaves, with values $\mathrm{leaf}(i)$. The node $(j+1,m)$ has children $(j,2m)$ and $(j,2m+1)$ and value
--   $$\operatorname{val}(j+1,m)=\mathrm{op}_{j+1,m}\bigl(\operatorname{val}(j,2m),\operatorname{val}(j,2m+1)\bigr).$$
--   The root is $(b,0)$.
--
--   2. **Stack evaluation.** The leaves are read from left to right while a stack holds the completed left-child bits that wait for their right sibling. When leaf $i$ is read with bit $\beta$, let $t$ be the number of trailing ones in the binary representation of $i$. The machine pops the top $t$ waiting bits $\ell_1,\dots,\ell_t$ and computes $v_0=\beta$, $v_r=\mathrm{op}_{r,\lfloor i/2^r\rfloor}(\ell_r,v_{r-1})$ for $r=1,\dots,t$, and pushes $v_t$.
--
--   3. **States and matrices.** Before leaf $i$ the stack holds as many bits as $i$ has binary ones. It is written as a state of $b$ bits, bottom of the stack first, padded with zeros; the empty stack is $0^b$. Reading leaf $i$ with bit $\beta$ maps states to states, and $M_i(\beta)$ is the $2^b\times 2^b$ zero-one matrix over $\mathbb{F}_2$ of this map: its entry at $(u,v)$ is $1$ exactly when state $u$ moves to state $v$.
--
--   4. **Unfolding a circuit.** For a gate $v$ of an explicit circuit, the node $(j,m)$ of its depth-$b$ unfolding carries the gate reached from $v$ along the path given by the $b-j$ binary digits of $m$, most significant first, going to the left predecessor on digit $0$ and to the right predecessor on digit $1$. An input or constant gate has no predecessors: the path stays on it, and its node operation ignores both children and returns the gate's own value.
--
--   These definitions are used to express the value of a gate after $b$ more rounds as one fixed entry of a product of $2^b$ transition matrices, each depending on a single bit of the previous slab's output.
--
--   **Formalization Note** The index of a node is its position from the left within its height, so the leaf index $i$ determines both the shape of the stack and the nodes that are evaluated when it is read. The number of trailing ones of $i$ is the exponent of $2$ in $i+1$. States are functions from $\{0,\dots,b-1\}$ to bits; this is the source's set of $W=2^b$ states.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8 to 9, proof of Theorem 1, paragraph "Depth-b slabs as ordered branching programs"

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds

namespace CatalyticNC2

/-- Value of a node of a complete binary formula. The node at height `j + 1` with
index `m` applies `op (j + 1) m` to the values of its two children, the nodes at
height `j` with indices `2 * m` (left) and `2 * m + 1` (right). The nodes at
height `0` are the leaves, and leaf `i` has value `leaf i`. In a formula of depth
`b` the root is the node at height `b` with index `0`, and there are `2 ^ b`
leaves. -/
def formulaValue (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => leaf m
  | j + 1, m =>
    op (j + 1) m (formulaValue op leaf j (2 * m)) (formulaValue op leaf j (2 * m + 1))

/-- Bottom-up gate evaluations after a leaf has been read. The stack holds the
completed left-child bits that wait for their right sibling, most recent first.
`combineUp op i t r v stack`: the node at height `r` on the path from leaf `i` to
the root has just been completed with value `v`, and `t` more waiting bits are to
be popped. Each pop takes the waiting left sibling `l` and replaces `v` by the
value `op (r + 1) (i / 2 ^ (r + 1)) l v` of the parent. When no pops remain, `v`
is pushed. -/
def combineUp (op : ℕ → ℕ → Bool → Bool → Bool) (i : ℕ) :
    ℕ → ℕ → Bool → List Bool → List Bool
  | 0, _, v, stack => v :: stack
  | _ + 1, _, v, [] => [v]
  | t + 1, r, v, l :: rest =>
    combineUp op i t (r + 1) (op (r + 1) (i / 2 ^ (r + 1)) l v) rest

/-- One transition of the depth-first stack evaluation: read leaf `i`, whose bit
is `bit`. If the binary representation of `i` ends in `t` ones (that is, `2 ^ t`
is the largest power of two dividing `i + 1`), pop `t` waiting bits, perform the
`t` gate evaluations bottom-up starting from the leaf bit, and push the result. -/
def stackStep (op : ℕ → ℕ → Bool → Bool → Bool) (i : ℕ) (bit : Bool)
    (stack : List Bool) : List Bool :=
  combineUp op i (padicValNat 2 (i + 1)) 0 bit stack

/-- A stack written as a state of `b` bits: the bottom of the stack first, then
trailing zeros. -/
def padStack (b : ℕ) (stack : List Bool) : Fin b → Bool :=
  fun k => stack.reverse.getD k.val false

/-- The live stack before leaf `i` is read: it holds as many bits as the binary
representation of `i` has ones, and they are the first bits of the state. -/
def unpadStack {b : ℕ} (i : ℕ) (u : Fin b → Bool) : List Bool :=
  ((List.ofFn u).take (Nat.digits 2 i).sum).reverse

/-- The transition on `b`-bit states made when leaf `i` is read with bit `bit`. -/
def slabTransition (op : ℕ → ℕ → Bool → Bool → Bool) (b i : ℕ) (bit : Bool)
    (u : Fin b → Bool) : Fin b → Bool :=
  padStack b (stackStep op i bit (unpadStack i u))

/-- The 0-1 transition matrix over `𝔽₂` of leaf `i`: rows and columns are the
`2 ^ b` states, and the entry at `(u, v)` is `1` exactly when reading leaf `i`
with bit `bit` moves state `u` to state `v`. -/
def slabMatrix (op : ℕ → ℕ → Bool → Bool → Bool) (b i : ℕ) (bit : Bool) :
    Matrix (Fin b → Bool) (Fin b → Bool) (ZMod 2) :=
  fun u v => if slabTransition op b i bit u = v then 1 else 0

/-- The gate at depth `len` below gate `v` reached by the path whose turns are the
`len` binary digits of `m`, most significant first: at an operation gate, digit 0
goes to the left predecessor and digit 1 to the right one; an input gate, a
constant gate or a missing gate has no predecessors and the path stays there. -/
def slabGate (C : Circuit) : ℕ → ℕ → ℕ → ℕ
  | 0, v, _ => v
  | len + 1, v, m =>
    match C[slabGate C len v (m / 2)]? with
    | some (.op _ l r) => if m % 2 = 0 then l else r
    | _ => slabGate C len v (m / 2)

/-- The operation at the node of height `j` and index `m` in the depth-`b`
unfolding of gate `v`: the Boolean function of the gate sitting there. An input
or constant gate ignores its two (padding) children and returns its own value. -/
def slabOp (C : Circuit) (x : List Bool) (b v : ℕ) (j m : ℕ) : Bool → Bool → Bool :=
  match C[slabGate C (b - j) v m]? with
  | some (.op f _ _) => f
  | some (.input i) => fun _ _ => x.getD i false
  | some (.const c) => fun _ _ => c
  | none => fun _ _ => false

end CatalyticNC2


