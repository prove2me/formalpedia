-- Prove2me | Definitions.hex_69.hex_63.Def_SscTensor
-- name    : SscTensor
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:37.63459+00:00
-- url     : https://prove2.me/theorems/69634081-742d-5280-a424-e60698849a08
-- title:
--   Boolean tensor networks with succinct vertex routines
-- statement:
--   A bipartite multigraph encodes Boolean circuits or equality checks at vertices. Its contraction counts satisfying edge assignments. The contracted value is represented in little-endian binary.

import Definitions.hex_28.hex_9f.Def_SscInputs
import Mathlib.Data.Fintype.Pi

namespace Ssc

/-- Circuit operands refer to input bits followed by earlier gates, in order. -/
inductive Gate
  | lit (b : Bool)
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

def Gate.eval (g : Gate) (wires : List Bool) : Bool :=
  match g with
  | .lit b => b
  | .neg i => !(wires[i]?.getD false)
  | .conj i j => (wires[i]?.getD false) && (wires[j]?.getD false)
  | .disj i j => (wires[i]?.getD false) || (wires[j]?.getD false)

def Gate.encode : Gate → List Symbol
  | .lit b => [.zero, .zero, bit b]
  | .neg i => [.zero, .one] ++ unary i
  | .conj i j => [.one, .zero] ++ unary i ++ unary j
  | .disj i j => [.one, .one] ++ unary i ++ unary j

abbrev Circuit := List Gate

def circuitEval (program : Circuit) (args : List Bool) : Bool :=
  ((program.foldl (fun wires gate => wires ++ [gate.eval wires]) args).getLast?).getD false

def encodeCircuit (program : Circuit) := unary program.length ++ program.flatMap Gate.encode

/-- An equality vertex is the fixed polynomial-time predicate that all incident bits agree. -/
inductive Entry
  | gates (program : Circuit)
  | equal

def Entry.eval : Entry → List Bool → Bool
  | .gates program, args => circuitEval program args
  | .equal, args => args.all (fun b => b == args.headD false)

def Entry.encode : Entry → List Symbol
  | .gates program => [.one] ++ encodeCircuit program
  | .equal => [.zero]

/-- A bipartite multigraph with indexed edges and a polynomially evaluable Boolean circuit at
each vertex. Incidences at a vertex are ordered by edge index. -/
structure Network (l r e : ℕ) where
  endpoints : Fin e → Fin l × Fin r
  left : Fin l → Entry
  right : Fin r → Entry

def leftEdges {l r e : ℕ} (G : Network l r e) (v : Fin l) :=
  (List.finRange e).filter fun i => decide ((G.endpoints i).1 = v)

def rightEdges {l r e : ℕ} (G : Network l r e) (v : Fin r) :=
  (List.finRange e).filter fun i => decide ((G.endpoints i).2 = v)

def entryOK {l r e : ℕ} (G : Network l r e) (x : Fin e → Bool) : Bool :=
  (List.finRange l).all (fun v => (G.left v).eval ((leftEdges G v).map x)) &&
  (List.finRange r).all (fun v => (G.right v).eval ((rightEdges G v).map x))

def contraction {l r e : ℕ} (G : Network l r e) : ℕ :=
  (Finset.univ.filter (fun x : Fin e → Bool => entryOK G x = true)).card

/-- Two bits per symbol preserve the circuit description's delimiters. -/
def symbolBits : Symbol → List Bool
  | .blank => [false, false]
  | .zero  => [false, true]
  | .one   => [true, false]
  | .sep   => [true, true]

def encodeTensorVertex {e : ℕ} (port : List (Fin e)) (description : List Bool) : List Symbol :=
  unary port.length ++ port.flatMap (fun i => unary i.val) ++
    unary description.length ++ description.map bit

/-- The general and Boolean contractions read the same ordered-port representation. -/
def encodePortNetwork {l r e : ℕ} (s prec ell : ℕ)
    (lp : Fin l → List (Fin e)) (rp : Fin r → List (Fin e))
    (ld : Fin l → List Bool) (rd : Fin r → List Bool) : List Symbol :=
  unary s ++ unary prec ++ unary ell ++ unary l ++ unary r ++ unary e ++
  (List.finRange l).flatMap (fun v => encodeTensorVertex (lp v) (ld v)) ++
  (List.finRange r).flatMap (fun v => encodeTensorVertex (rp v) (rd v))

def encodeNetwork {l r e : ℕ} (s prec : ℕ) (G : Network l r e) : List Symbol :=
  encodePortNetwork s prec 1 (leftEdges G) (rightEdges G)
    (fun v => (G.left v).encode.flatMap symbolBits) (fun v => (G.right v).encode.flatMap symbolBits)

def bitsValue (bits : List Bool) : ℕ :=
  bits.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

def residueAnswer (prec z : ℕ) (bits : List Bool) : Prop :=
  bits.length = prec ∧ bitsValue bits = z % (2^prec)

noncomputable def cspExponent (s : ℕ) : ℝ := s / Real.sqrt (Real.logb 2 s)

/-- The computational conclusion of the Boolean specialization of the external contraction
theorem, with an explicit density constant and a single uniform machine. -/
def TensorSolver (A : ℕ) : Prop :=
  ∃ (q : ℕ) (M : Machine q) (c p : ℕ), 0 < c ∧
    ∀ (s prec l r e : ℕ) (G : Network l r e),
      2 ≤ s → 0 < prec → prec ≤ A*s → l+r ≤ A*s → e ≤ A*s →
      (∀ v, (leftEdges G v).length ≤ ⌈(s : ℝ)^(9/10 : ℝ)⌉₊) →
      (∀ v, (rightEdges G v).length ≤ ⌈(s : ℝ)^(9/10 : ℝ)⌉₊) →
      let input := encodeNetwork s prec G
      ∃ t : ℕ, HaltsUsing M input (residueAnswer prec (contraction G))
        t ((s + input.length + 2)^p) ∧
        (t : ℝ) ≤ (2 : ℝ)^((c : ℝ)*cspExponent s) * ((s + input.length + 2 : ℕ) : ℝ)^p

end Ssc


