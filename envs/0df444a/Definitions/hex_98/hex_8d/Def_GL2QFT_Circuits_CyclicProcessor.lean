-- Prove2me | Definitions.hex_98.hex_8d.Def_GL2QFT_Circuits_CyclicProcessor
-- name    : GL2QFT_Circuits_CyclicProcessor
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T07:08:01.199515+00:00
-- url     : https://prove2.me/theorems/988d69ba-8636-598b-90e4-a86a01091d5a
-- title:
--   Explicit reversible clock arithmetic circuits
-- statement:
--   A reversible Boolean straight-line program implements the two clock-controlled translations in modular phase estimation. One subtracts the clock value from the Fourier register. The other rounds the estimated phase and subtracts the nearest residue from the accumulator. The definition specifies the full layout and the emitted Clifford+$T$ instructions.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Reversible arithmetic compiler adapted from dmitry’s accepted Prove2Me proofs of qftModN_post_arith_poly and qftModN_roundDiv_c6_poly.

import Definitions.hex_26.hex_3c.Def_GL2QFT_Circuits_CyclicClock
import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators

/-! The Boolean reversible arithmetic compiler and Clifford+T Toffoli expansion
are adapted from dmitry’s accepted Prove2Me proofs of qftModN_post_arith_poly and
qftModN_roundDiv_c6_poly (Apache-2.0). This file contains the computational definitions
of the two clock-controlled residue translations, including their scratch layout. -/
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open scoped Matrix

namespace SortToolbox.Engine

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

def ccx3Mid : List (Instr 3) :=
  ([.h 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] : List (Instr 3)) ++ tdg 2 ++
  ([.cnot 0 2 (by decide), .t 2, .h 2] : List (Instr 3))

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ ([.t 1, .cnot 0 1 (by decide), .t 0] : List (Instr 3)) ++ tdg 1 ++
  ([.cnot 0 1 (by decide)] : List (Instr 3))

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

abbrev RGate := ℕ × ℕ × ℕ × ℕ

abbrev BState := ℕ × List RGate

def rgX (i : ℕ) : RGate := (0, i, 0, 0)

def rgCnot (i j : ℕ) : RGate := (1, i, j, 0)

def rgCcx (i j k : ℕ) : RGate := (2, i, j, k)

def RGate.toInstr (n : ℕ) (g : RGate) : List (Instr n) :=
  if h0 : g.1 = 0 then
    if hi : g.2.1 < n then [.x ⟨g.2.1, hi⟩] else []
  else if h1 : g.1 = 1 then
    if hij : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.1 ≠ g.2.2.1 then
      [.cnot ⟨g.2.1, hij.1⟩ ⟨g.2.2.1, hij.2.1⟩ (fun h => hij.2.2 (congrArg Fin.val h))]
    else []
  else if h2 : g.1 = 2 then
    if hijk : g.2.1 < n ∧ g.2.2.1 < n ∧ g.2.2.2 < n ∧
        g.2.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.2 ∧ g.2.2.1 ≠ g.2.2.2 then
      mapCirc (wire3 ⟨g.2.1, hijk.1⟩ ⟨g.2.2.1, hijk.2.1⟩ ⟨g.2.2.2, hijk.2.2.1⟩
        (fun h => hijk.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => hijk.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileRaw (n : ℕ) (gs : List RGate) : List (Instr n) :=
  gs.flatMap (RGate.toInstr n)

def natToBools (cap : List Bool) (n : ℕ) : List Bool :=
  (cap.foldl (fun (st : ℕ × List Bool) (_ : Bool) => (st.1 / 2, (st.1 % 2 = 1) :: st.2)) (n, [])).2.reverse

def constBit (b : Bool) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, if b then rgX st.1 :: st.2 else st.2))

def notBit (a : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgX st.1 :: rgCnot a st.1 :: st.2))

def xorBit (a b : ℕ) (st : BState) : ℕ × BState :=
  (st.1, (st.1 + 1, rgCnot b st.1 :: rgCnot a st.1 :: st.2))

def andBit (a b : ℕ) (st : BState) : ℕ × BState :=
  if a = b then (st.1, (st.1 + 1, rgCnot a st.1 :: st.2))
  else (st.1, (st.1 + 1, rgCcx a b st.1 :: st.2))

def muxBit (sel a b : ℕ) (st : BState) : ℕ × BState :=
  let p1 := xorBit a b st
  let p2 := andBit sel p1.1 p1.2
  xorBit b p2.1 p2.2

def fullAdder (a b cin : ℕ) (st : BState) : (ℕ × ℕ) × BState :=
  let p1 := xorBit a b st
  let p2 := xorBit p1.1 cin p1.2
  let p3 := andBit a b p2.2
  let p4 := andBit p1.1 cin p3.2
  let p5 := xorBit p3.1 p4.1 p4.2
  ((p2.1, p5.1), p5.2)

def constBitsStep (acc : List ℕ × BState) (b : Bool) : List ℕ × BState :=
  let p := constBit b acc.2
  (p.1 :: acc.1, p.2)

def constBits (bs : List Bool) (st : BState) : List ℕ × BState :=
  let r := bs.foldl constBitsStep ([], st)
  (r.1.reverse, r.2)

def notBitsStep (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let p := notBit x acc.2
  (p.1 :: acc.1, p.2)

def notBits (xs : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl notBitsStep ([], st)
  (r.1.reverse, r.2)

def addBitsStep (acc : (List ℕ × List ℕ × ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ × ℕ) × BState :=
  let y := acc.1.2.1.head?.getD 0
  let ys' := acc.1.2.1.drop 1
  let c := acc.1.2.2
  let p := fullAdder x y c acc.2
  ((p.1.1 :: acc.1.1, ys', p.1.2), p.2)

def addBitsAux (xs ys : List ℕ) (cin : ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let r := xs.foldl addBitsStep (([], ys, cin), st)
  ((r.1.1.reverse, r.1.2.2), r.2)

def subLtBits (xs ys : List ℕ) (st : BState) : (List ℕ × ℕ) × BState :=
  let p1 := notBits ys st
  let p2 := constBit true p1.2
  let p3 := addBitsAux xs p1.1 p2.1 p2.2
  let p4 := notBit p3.1.2 p3.2
  ((p3.1.1, p4.1), p4.2)

def muxBitsStep (sel : ℕ) (acc : (List ℕ × List ℕ) × BState) (x : ℕ) : (List ℕ × List ℕ) × BState :=
  let y := acc.1.2.head?.getD 0
  let ys' := acc.1.2.drop 1
  let p := muxBit sel x y acc.2
  ((p.1 :: acc.1.1, ys'), p.2)

def muxBits (sel : ℕ) (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  let r := xs.foldl (muxBitsStep sel) (([], ys), st)
  (r.1.1.reverse, r.2)

def mulBitsStep (z0 : ℕ) (ysPad : List ℕ) (acc : List ℕ × BState) (x : ℕ) : List ℕ × BState :=
  let L := ysPad.length
  let shifted := z0 :: acc.1.take (L - 1)
  let added := addBitsAux shifted ysPad z0 acc.2
  muxBits x added.1.1 shifted added.2

def mulBits (xs ys : List ℕ) (st : BState) : List ℕ × BState :=
  if xs.isEmpty then
    let cz := constBit false st
    (List.replicate ys.length cz.1, cz.2)
  else
    let cz := constBit false st
    let z0 := cz.1
    let ysPad := ys ++ List.replicate xs.length z0
    let acc0 := List.replicate ysPad.length z0
    xs.reverse.foldl (mulBitsStep z0 ysPad) (acc0, cz.2)

def divModStep (z0 : ℕ) (nExt : List ℕ) (acc : (List ℕ × List ℕ) × BState) (b : ℕ) :
    (List ℕ × List ℕ) × BState :=
  let W := nExt.length - 1
  let remExt := b :: acc.1.2
  let sub := subLtBits remExt nExt acc.2
  let rem := muxBits sub.1.2 (remExt.take W) (sub.1.1.take W) sub.2
  let qbit := notBit sub.1.2 rem.2
  ((qbit.1 :: acc.1.1, rem.1), qbit.2)

def divModConstBits (aBits : List ℕ) (nBits : List Bool) (st : BState) : (List ℕ × List ℕ) × BState :=
  let cz := constBit false st
  let z0 := cz.1
  let nConst := constBits nBits cz.2
  let nExt := nConst.1 ++ [z0]
  let rem0 := List.replicate nBits.length z0
  aBits.reverse.foldl (divModStep z0 nExt) (([], rem0), nConst.2)

def swapPairGates (a b : ℕ) : List RGate :=
  [rgCnot a b, rgCnot b a, rgCnot a b]

def swapPairsRaw (xs ys : List ℕ) : List RGate :=
  (List.zipWith swapPairGates xs ys).flatten

def bennettCircuit (inWires gsF_out : List ℕ) (gsF : List RGate)
    (gsFinv_out : List ℕ) (gsFinv : List RGate) (M : ℕ) : List RGate :=
  let tmp := (List.range inWires.length).map (· + M)
  (gsF ++ List.zipWith rgCnot gsF_out tmp ++ gsF.reverse) ++
  swapPairsRaw inWires tmp ++
  (gsFinv ++ List.zipWith rgCnot gsFinv_out tmp ++ gsFinv.reverse)
end SortToolbox.Engine

namespace SortToolbox
open Engine

abbrev Wires := List ℕ

abbrev Table := List Wires

def zeros (cap : List Bool) (z : ℕ) : Wires := cap.map fun _ => z

def allowance (w : ℕ) := 64*(w+1)^2

def Lit (cap : List Bool) (n : ℕ) (st : BState) := constBits (natToBools cap n) st

def Add (x y : Wires) (z : ℕ) (st : BState) : Wires × BState :=
  let a := addBitsAux x y z st
  (a.1.1,a.2)

def Mul (cap : List Bool) (x y : Wires) (st : BState) : Wires × BState :=
  let p := mulBits x y st
  (p.1.take cap.length,p.2)

def QuotRem (quo : Bool) (cap : List Bool) (x : Wires) (n : ℕ) (st : BState) : Wires × BState :=
  let p := divModConstBits x (natToBools cap n) st
  (if quo then p.1.1 else p.1.2,p.2)

def Cond (x y a b : Wires) (st : BState) : Wires × BState :=
  let p := subLtBits x y st
  muxBits p.1.2 a b p.2

def Sub (cap : List Bool) (z : ℕ) (x y : Wires) (st : BState) : Wires × BState :=
  let p := subLtBits x y st
  muxBits p.1.2 (zeros cap z) p.1.1 p.2

inductive Parameter
  | num (n : ℕ) | order | split | norm | squareMinusOne
deriving Inhabited

def Parameter.val (q : ℕ) : Parameter → ℕ
  | .num n => n | .order => q | .split => q-1 | .norm => q+1 | .squareMinusOne => q*q-1

inductive Step
  | lit (p : Parameter)
  | add (i j : ℕ) | sub (i j : ℕ) | mul (i j : ℕ)
  | divmod (quo : Bool) (i : ℕ) (p : Parameter)
  | cond (i j a b : ℕ)
deriving Inhabited

def runStep (op : Step) (q : ℕ) (cap : List Bool) (z : ℕ) (t : Table) (st : BState) : Wires × BState :=
  let atW := fun i => t[i]?.getD (zeros cap z)
  match op with
  | .lit p => Lit cap (p.val q) st
  | .add i j => Add (atW i) (atW j) z st
  | .sub i j => Sub cap z (atW i) (atW j) st
  | .mul i j => Mul cap (atW i) (atW j) st
  | .divmod quo i p => QuotRem quo cap (atW i) (p.val q) st
  | .cond i j a b => Cond (atW i) (atW j) (atW a) (atW b) st
end SortToolbox

namespace ClockArith
open SortToolbox SortToolbox.Engine

def low (w t : ℕ) := 2*w+t

def span (w t : ℕ) := low w t+4

def slot (hi : Bool) (w : ℕ) := if hi then w else 0

def addr (o len zero j : ℕ) := if j< len then o+j else zero

def inword (o len zero : ℕ) (l : Str) := (List.range l.length).map (addr o len zero)

def inputs (hi : Bool) (w t : ℕ) (l : Str) :=
  [inword (slot hi w) w (low w t) l,inword (2*w) t (low w t) l]

def run (q : ℕ → ℕ) (cap : List Bool) (z : ℕ) : List (ℕ × Step) → Table → BState → Table × BState
  | [], t, st => (t,st)
  | op :: ops, t, st =>
    let p := runStep op.2 (q op.1) cap z t st
    run q cap z ops (t ++ [p.1]) p.2

def params (N M i : ℕ) := if i=0 then N else if i=1 then M else 2*M

def ops (hi inv : Bool) : List (ℕ × Step) := [(0,.lit .order),(0,.mul 1 2),(0,.add 3 3),(1,.lit .order),
  (0,.add 4 5),(2,.divmod true 6 .order),(0,.divmod false (if hi then 1 else 7) .order),
  (0,.add 0 2),(0,if inv then .add 0 8 else .sub 9 8),(0,.divmod false 10 .order)]

def lookup (z : ℕ) (T : Table) (a b : ℕ) := ((T[a]?.getD [])[b]?).getD z

def loc (hi : Bool) (w t i : ℕ) (T : Table) := if slot hi w≤ i ∧ i< slot hi w+w then lookup (low w t) T 11 (i-slot hi w) else i

def reg (w t : ℕ) := List.range (low w t)

def build (hi inv : Bool) (w t N M : ℕ) (l : Str) : Wires × BState :=
  let z := low w t
  let p := run (params N M) l z (ops hi inv) (inputs hi w t l) (z+1,[])
  ((reg w t).map (fun i => loc hi w t i p.1),p.2)

def top (w t : ℕ) (l : Str) := low w t+1+10*allowance l.length

def net (hi : Bool) (w t N M : ℕ) (l : Str) : List RGate :=
  let a := build hi false w t N M l
  let b := build hi true w t N M l
  bennettCircuit (reg w t) a.1 a.2.2.reverse b.1 b.2.2.reverse (top w t l)

def tape (w t : ℕ) := List.replicate (span w t) true

def circuit (hi : Bool) : Layers := fun w t N => compileRaw (host w t) (net hi w t N (2^t) (tape w t))
end ClockArith


