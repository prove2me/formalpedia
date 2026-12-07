-- Prove2me | Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
-- name    : TrapClifford_Model_LinCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:17.707552+00:00
-- url     : https://prove2.me/theorems/9ac54a5b-e842-5ccb-a3e2-f26e8ca2218e
-- title:
--   Linear arithmetic circuits over $\mathbb F_q$: evaluation, size, depth, matrix computed
-- statement:
--   A **linear arithmetic circuit** over a finite field $\mathbb F_q$ has $n_{\mathrm{in}}$ input wires and a list of gates. Each gate creates a new wire carrying either the sum of two earlier wires or a field constant times one earlier wire (fan-in at most $2$, unrestricted fan-out). Its outputs are a list of wires. A reference to a wire that does not exist reads $0$.
--
--   The **size** is the number of gates. The **depth** of a wire is $0$ for an input and one more than its deepest argument for a gate; the depth of the circuit is the largest depth of an output. The circuit **computes** the $a\times b$ matrix $M$ if it has $b$ inputs, $a$ outputs, and outputs $Mx$ on every $x\in\mathbb F_q^b$. The matrix of the map it computes has as column $j$ its output on the $j$-th standard basis vector.
--
--   Field elements are coded by a fixed bijection $\mathbb F_q\simeq\{0,\dots,q-1\}$. Circuits, matrices and vectors have fixed word encodings.
--
--   These are the trapdoor circuits of Section 2: "all circuits we construct … use only additions and multiplications by field constants" (Remark 2.12). Their size measures evaluation cost (Lemmas 2.10, 2.16), and their depth is the bounded-fan-in, unrestricted-fan-out depth of Section 2.6.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Remark 2.12 (p. 11); Section 2.6 (p. 16)

import Mathlib
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM

set_option autoImplicit false

open Matrix

namespace TrapClifford

/-!
# Linear arithmetic circuits over a finite field

Hhan–Lee, arXiv:2610.01848v1. The trapdoor circuits of Section 2 "use only additions and
multiplications by field constants" (Remark 2.12, p. 11); their cost is their size (Lemmas 2.10,
2.16) and, in Section 2.6 (p. 16), their depth "using bounded-fan-in linear arithmetic circuits
over the fixed field `F_q`, with unrestricted fan-out".

Wires are numbered: the inputs are wires `0, …, nIn − 1` and gate `k` creates wire `nIn + k`.
A reference to a wire that does not exist (yet) reads the value `0`.
-/

variable (F : Type) [Field F]

/-- A gate of a linear circuit: the sum of two wires, or a field constant times a wire
(fan-in at most two). -/
inductive LGate : Type
  | add (i j : ℕ)
  | smul (c : F) (i : ℕ)

/-- A linear arithmetic circuit: number of inputs, gates in topological order, output wires. -/
structure LinCircuit where
  nIn : ℕ
  gates : List (LGate F)
  outs : List ℕ

variable {F}

/-- The value of a gate given the values of the wires created so far. -/
def LGate.val (ws : List F) : LGate F → F
  | .add i j => ws.getD i 0 + ws.getD j 0
  | .smul c i => c * ws.getD i 0

/-- The values of all wires on input `x` (input wires first). -/
def LinCircuit.wires (C : LinCircuit F) (x : List F) : List F :=
  C.gates.foldl (fun ws g => ws ++ [g.val ws]) x

/-- The output of the circuit on input `x`. -/
def LinCircuit.eval (C : LinCircuit F) (x : List F) : List F :=
  C.outs.map fun o => (C.wires x).getD o 0

/-- The size: the number of gates. -/
def LinCircuit.size (C : LinCircuit F) : ℕ := C.gates.length

/-- The depth of every wire: inputs have depth `0`, a gate has depth one more than its deepest
argument. -/
def LinCircuit.wireDepths (C : LinCircuit F) : List ℕ :=
  C.gates.foldl (fun ds g => ds ++ [match g with
    | .add i j => max (ds.getD i 0) (ds.getD j 0) + 1
    | .smul _ i => ds.getD i 0 + 1]) (List.replicate C.nIn 0)

/-- The depth: the largest depth of an output wire. -/
def LinCircuit.depth (C : LinCircuit F) : ℕ :=
  (C.outs.map fun o => C.wireDepths.getD o 0).foldl max 0

/-- `C` computes the linear map `x ↦ M x` of the `a × b` matrix `M`: it has `b` inputs, `a`
outputs, and outputs `M x` on every `x ∈ F^b`. -/
def LinCircuit.Computes {a b : ℕ} (C : LinCircuit F) (M : Matrix (Fin a) (Fin b) F) : Prop :=
  C.nIn = b ∧ C.outs.length = a ∧ ∀ x : Fin b → F, C.eval (List.ofFn x) = List.ofFn (M *ᵥ x)

/-- The `a × b` matrix of the linear map computed by the circuit (column `j` is the output on the
`j`-th standard basis vector). -/
def LinCircuit.toMatrix (C : LinCircuit F) (a b : ℕ) : Matrix (Fin a) (Fin b) F :=
  fun i j => (C.eval (List.ofFn (Pi.single j (1 : F)))).getD i 0

variable [Fintype F]

/-- The word code of a field element, through the fixed bijection `F ≃ Fin q`. -/
noncomputable def fcode (c : F) : ℕ := (Fintype.equivFin F c : ℕ)

/-- Word encoding of a gate. -/
noncomputable def LGate.code : LGate F → List ℕ
  | .add i j => [0, i, j]
  | .smul c i => [1, fcode c, i]

/-- Word encoding of a circuit: `[nIn, #gates, #outs]`, three words per gate, the output wires. -/
noncomputable def LinCircuit.encode (C : LinCircuit F) : List ℕ :=
  C.nIn :: C.gates.length :: C.outs.length :: (C.gates.flatMap LGate.code ++ C.outs)

/-- Word encoding of a list of circuits: their number followed by their encodings. -/
noncomputable def encodeCircuits (cs : List (LinCircuit F)) : List ℕ :=
  cs.length :: cs.flatMap LinCircuit.encode

/-- Word encoding of an `a × b` matrix, row by row. -/
noncomputable def encMat {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) : List ℕ :=
  (List.ofFn fun i => List.ofFn fun j => fcode (M i j)).flatten

/-- Word encoding of a vector. -/
noncomputable def encVec {a : ℕ} (v : Fin a → F) : List ℕ := List.ofFn fun i => fcode (v i)

end TrapClifford


