-- Prove2me | Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
-- name    : PPSLattice_HomEvalNand
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T21:20:40.819427+00:00
-- url     : https://prove2.me/theorems/c9424059-d7c8-582b-8019-f65e63af736e
-- title:
--   Straight-line NAND evaluator for lattice homomorphic computation
-- statement:
--   Define the two matrix-valued algorithms for homomorphic computation on a straight-line, single-output NAND circuit. The inputs are the modulus $q$, the row count $n$, the gadget width $m$, the number $\ell$ of input wires, the matrix $B\in\mathbb{Z}_q^{n\times\ell m}$, and the circuit. The witness algorithm also takes a Boolean input vector $x$.
--
--   For input wire $i$, its image is the $i$th block of $B$ and its witness is the corresponding block selector. A missing wire represents the constant zero. At a NAND gate with input images $U,V$, witnesses $J,K$, and left value $a$, compute
--   $$
--   U_{\rm out}=G-U\,G^{-1}(V),\qquad
--   J_{\rm out}=-J\,G^{-1}(V)-aK.
--   $$
--   Here $G$ is the published gadget matrix and $G^{-1}(V)$ is its published binary digit decomposition. The image algorithm uses only $B$ and the circuit. The witness algorithm also tracks wire values and processes the same gates in order.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission (manuscript sha256 7f9c493f…), §3.1, Homomorphic Computation, properties (1)–(2), pp.16–17 and Gadget Matrix, p.16. Explicit NAND recurrence for the published invariant.

import Definitions.hex_bb.hex_d1.Def_PPSLattice_HomEval
import Definitions.hex_0c.hex_a9.Def_PPSLattice_gadget
import Definitions.hex_92.hex_9f.Def_PPSLattice_gadgetInv

set_option autoImplicit false

namespace PPSLattice

namespace HomEvalNand

def extendWires {α : Type} (fallback : α) (nand : α → α → α)
    (wires : List α) (gate : ℕ × ℕ) : List α :=
  wires ++ [nand (wires.getD gate.1 fallback) (wires.getD gate.2 fallback)]

def inputImage {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (i : Fin ell) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  Matrix.of fun r c => B r (finProdFinEquiv (i, c))

def inputWitness (q : ℕ) {m ell : ℕ} (i : Fin ell) :
    Matrix (Fin (ell * m)) (Fin m) (ZMod q) :=
  Matrix.of fun r c => if r = finProdFinEquiv (i, c) then 1 else 0

def imageNand {q n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod q)) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  gadget q n m - A * gadgetInv q n m B

structure EvalWire (q n m ell : ℕ) where
  image : Matrix (Fin n) (Fin m) (ZMod q)
  witness : Matrix (Fin (ell * m)) (Fin m) (ZMod q)
  value : Bool
  depth : ℕ

def EvalWire.fallback (q n m ell : ℕ) : EvalWire q n m ell :=
  ⟨0, 0, false, 0⟩

def EvalWire.input {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (x : List Bool) (i : Fin ell) :
    EvalWire q n m ell :=
  ⟨inputImage B i, inputWitness q i, x.getD i false, 0⟩

def EvalWire.nand {q n m ell : ℕ} (a b : EvalWire q n m ell) :
    EvalWire q n m ell :=
  ⟨imageNand a.image b.image,
    -(a.witness * gadgetInv q n m b.image) - if a.value then b.witness else 0,
    !(a.value && b.value), 1 + max a.depth b.depth⟩

def evaluatedWires {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) (x : List Bool) :
    List (EvalWire q n m ell) :=
  f.gates.foldl (extendWires (EvalWire.fallback q n m ell) EvalWire.nand)
    (List.ofFn (EvalWire.input B x))

def evaluatedImages {q n m ell : ℕ}
    (B : Matrix (Fin n) (Fin (ell * m)) (ZMod q)) (f : RestrictedDec.Circuit) :
    List (Matrix (Fin n) (Fin m) (ZMod q)) :=
  f.gates.foldl (extendWires 0 imageNand) (List.ofFn (inputImage B))

end HomEvalNand

open HomEvalNand

/-- The straight-line gadget evaluator for the paper's NAND circuit model. -/
def homEvalNand : HomEval where
  evalF _ _ _ _ B f :=
    (evaluatedImages B f).getD (f.outs.headD 0) 0
  evalFX q n m ell B f x :=
    if n = 0 then 0
    else ((evaluatedWires B f x).getD (f.outs.headD 0) (EvalWire.fallback q n m ell)).witness

end PPSLattice


