-- Prove2me | Definitions.hex_b7.hex_c1.Def_SscContraction
-- name    : SscContraction
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:52.214471+00:00
-- url     : https://prove2.me/theorems/b7c15bc3-2bb4-5a0d-b606-f403f04260da
-- title:
--   The truncated-ring tensor contraction and its uniform TM interface
-- statement:
--   General Boolean-port tensors have entries in polynomials over integers modulo a power of two, truncated at any permitted length. The input has ordered ports, succinct vertex descriptions and a single entry-evaluation TM with explicit resource bounds.

import Definitions.hex_69.hex_63.Def_SscTensor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

namespace Ssc.D1

/-- Both port lists are ordered. An edge number is shared by exactly two ports, one on each
side. An empty list represents an isolated vertex with a scalar entry. -/
structure Input where
  s : ℕ
  prec : ℕ
  ell : ℕ
  left : ℕ
  right : ℕ
  edges : ℕ
  leftPort : Fin left → List (Fin edges)
  rightPort : Fin right → List (Fin edges)
  leftDescription : Fin left → List Bool
  rightDescription : Fin right → List Bool

abbrev Vertex (I : Input) := Fin I.left ⊕ Fin I.right
abbrev Coeff (I : Input) := ZMod (2^I.prec)

def ports (I : Input) : Vertex I → List (Fin I.edges) := Sum.elim I.leftPort I.rightPort

def encode (I : Input) : List Ssc.Symbol :=
  Ssc.encodePortNetwork I.s I.prec I.ell I.leftPort I.rightPort I.leftDescription I.rightDescription

def query (I : Input) (v : Vertex I) (args : List Bool) : List Ssc.Symbol :=
  encode I ++ (match v with
    | .inl i => [Ssc.Symbol.zero] ++ Ssc.unary i.val
    | .inr i => [Ssc.Symbol.one] ++ Ssc.unary i.val) ++ args.map Ssc.bit

/-- Each coordinate is encoded by exactly prec little-endian bits. Representing only the first
ell coefficients gives the canonical residue modulo V^ell. -/
def record (I : Input) (value : Polynomial (Coeff I)) : List Bool :=
  (List.finRange I.ell).flatMap (fun j =>
    (List.finRange I.prec).map (fun b => ((value.coeff j.val).val).testBit b.val))

abbrev Entry (I : Input) := Vertex I → List Bool → Polynomial (Coeff I)

/-- Contract in the polynomial ring and take the remainder by the monic polynomial V^ell. -/
noncomputable def value (I : Input) (entry : Entry I) : Polynomial (Coeff I) :=
  Polynomial.modByMonic
    (Finset.univ.sum (fun x : Fin I.edges → Bool =>
      Finset.univ.prod (fun v : Fin I.left => entry (.inl v) ((I.leftPort v).map x)) *
      Finset.univ.prod (fun v : Fin I.right => entry (.inr v) ((I.rightPort v).map x))))
    (Polynomial.X ^ I.ell)

def Admissible (C vertexDegree : ℕ) (I : Input) : Prop :=
  2 ≤ I.s ∧ 1 ≤ I.prec ∧ I.prec ≤ C*I.s ∧ 1 ≤ I.ell ∧ I.ell ≤ C*I.s ∧
  I.edges ≤ C*I.s ∧ I.left+I.right ≤ (I.s+2)^vertexDegree ∧
  ((List.finRange I.left).flatMap I.leftPort).Perm (List.finRange I.edges) ∧
  ((List.finRange I.right).flatMap I.rightPort).Perm (List.finRange I.edges) ∧
  ∀ v : Vertex I, (ports I v).length ≤ ⌈(I.s : ℝ)^(9/10:ℝ)⌉₊

/-- The entry routine is a fixed finite-state TM. Its transition and tape bounds apply to
every vertex and to every bit string of exactly the arity of that vertex. -/
def Evaluates {q : ℕ} (evalM : Ssc.Machine q) (A b : ℕ) (I : Input) (entry : Entry I) : Prop :=
  let size := I.s+(encode I).length+2
  ∀ v : Vertex I, ∀ args : List Bool, args.length = (ports I v).length →
    ∃ t : ℕ, Ssc.HaltsUsing evalM (query I v args) (fun out => out = record I (entry v args))
      t (size^b) ∧
      (t:ℝ) ≤ (size:ℝ)^b * (2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))

/-- The computational conclusion of the general contraction theorem for one fixed
entry machine and fixed bounds. All resource constants precede the input quantifier. -/
def Solver (C A b vertexDegree : ℕ) {q : ℕ} (evalM : Ssc.Machine q) : Prop :=
  ∃ (q' : ℕ) (M : Ssc.Machine q') (c d : ℕ), 0 < c ∧
    ∀ (I : Input) (entry : Entry I), Admissible C vertexDegree I → Evaluates evalM A b I entry →
      let word := encode I
      let size := I.s+word.length+2
      ∃ t : ℕ, Ssc.HaltsUsing M word (fun out => out = record I (value I entry)) t (size^d) ∧
        (t:ℝ) ≤ (size:ℝ)^d * (2:ℝ)^((c:ℝ)*Ssc.cspExponent I.s)

end Ssc.D1


