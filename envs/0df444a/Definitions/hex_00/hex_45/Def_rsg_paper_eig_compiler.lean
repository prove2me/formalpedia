-- Prove2me | Definitions.hex_00.hex_45.Def_rsg_paper_eig_compiler
-- name    : rsg_paper_eig_compiler
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T02:39:41.921597+00:00
-- url     : https://prove2.me/theorems/0045a29c-3d36-5fee-95c0-65138a0ff3ec
-- title:
--   Graph-word compiler for EIG recognition
-- statement:
--   The deterministic reduction for EIG recognition parses a binary word as a 3-CNF instance, replacing a noncanonical encoding by a fixed unsatisfiable formula. It builds the clausal grid, encodes its local label arithmetic and translation constraints, computes the pair-orbit colors by binary elimination, and applies the color-removal and bipartite constructions. Its output is an ordinary graph word. The associated promise records connectedness, vertex transitivity, bipartiteness, primeness, and a fourth-power-trivial exchange on every edge.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs v2, https://hexagonmath.org/2611.01261v2, Theorem 4.2 and Appendix A.

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

/-! Numeric graph-word compiler for Theorem 4.2 of Riemannian Symmetric Graphs. -/

namespace RSGPaper.VIGSATParser

open RSGRecognition

abbrev Triple := Literal × Literal × Literal

abbrev Clauses := List Triple

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]

def toFormula (cs : Clauses) : Formula := cs.map toClause

def fromClause (c : Clause) : Triple := (c 0, c 1, c 2)

def fromFormula (F : Formula) : Clauses := F.map fromClause

def readLiteral (w : RSGRecognition.Word) : Literal × RSGRecognition.Word :=
  let number := QMCNumericRuntime.readNat w.tail
  ((number.1, w.head?.getD false), number.2)

def readClause (w : RSGRecognition.Word) : Triple × RSGRecognition.Word :=
  let a := readLiteral w
  let b := readLiteral a.2
  let c := readLiteral b.2
  ((a.1, b.1, c.1), c.2)

def renderLiteral (l : Literal) : RSGRecognition.Word :=
  l.2 :: ((l.1.bits.map (fun _ => true)) ++ false :: l.1.bits)

def renderClause (c : Triple) : RSGRecognition.Word :=
  renderLiteral c.1 ++ renderLiteral c.2.1 ++ renderLiteral c.2.2

def renderFormula (cs : Clauses) : RSGRecognition.Word := cs.flatMap renderClause

abbrev ParseState := RSGRecognition.Word × Clauses

def step (state : ParseState) (_ : Bool) : ParseState :=
  if state.1.isEmpty then state
  else let c := readClause state.1; (c.2, c.1 :: state.2)

def parse (w : RSGRecognition.Word) : Clauses :=
  (w.foldl step (w, [])).2.reverse

def canonical (w : RSGRecognition.Word) : Bool := renderFormula (parse w) == w

end RSGPaper.VIGSATParser

namespace RSGPaper.EIGGridCircuit

abbrev Width (k l : ℕ) := 19 + (5 * k + (4 * l + (2 * (k + 1) + 3 * (l + 1))))

end RSGPaper.EIGGridCircuit

namespace RSGPaper.VIGGraphWord

open RSGRecognition

def encode {A : Type} (vertices : List A) (adjacent : A → A → Bool) : Word :=
  vertices.map (fun _ => true) ++ [false] ++ vertices.flatMap (fun u => vertices.map (adjacent u))

end RSGPaper.VIGGraphWord

namespace RSGPaper.EIGLinearSolve

abbrev Word := List Bool

abbrev Row := Word × Bool

def dot : Word → Word → Bool
  | b :: more, a :: rest => (b && a) ^^ dot more rest
  | _, _ => false

def addRows : Word → Word → Word
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a ^^ b) :: addRows as bs

def first (r : Row) : Bool := r.1.head?.getD false

def dropFirst (r : Row) : Row := (r.1.tail, r.2)

def eliminateWith (pivot r : Row) : Row :=
  if first r then (addRows r.1.tail pivot.1.tail, r.2 ^^ pivot.2) else dropFirst r

def eliminate (rows : List Row) : List Row :=
  match rows.find? first with
  | none => rows.map dropFirst
  | some pivot => rows.map (eliminateWith pivot)

def run : ℕ → List Row → Bool
  | 0, rows => rows.all (fun r => !r.2)
  | n + 1, rows => run n (eliminate rows)

def Holds (rows : List Row) (values : Word) : Prop := ∀ r ∈ rows, dot r.1 values = r.2

end RSGPaper.EIGLinearSolve

namespace RSGPaper.EIGNumericRuntime

open OAI.MetricKMedian.Binary

def widthFuel (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

def powerOfTwo (digits : List Bool) : ℕ := Word.value (digits.map (fun _ => false) ++ [true])

def boundedRange (fuel : List Bool) (n : ℕ) : List ℕ := (List.range fuel.length).take n

def budgetPower : ℕ → List Bool → List Bool
  | 0, _ => [false]
  | p + 1, fuel => (fuel.product (budgetPower p fuel)).map (fun _ => false)

def scaleTwo : ℕ → List Bool → List Bool
  | 0, fuel => fuel
  | p + 1, fuel => let f := scaleTwo p fuel; f ++ f

end RSGPaper.EIGNumericRuntime

namespace RSGPaper.EIGRawData

open RSGRecognition EIGNumericRuntime VIGSATParser

def literalIds (clause : Triple) : List ℕ := [clause.1.1, clause.2.1.1, clause.2.2.1]

def occurrences (cs : Clauses) : List ℕ := cs.flatMap literalIds

def varFuel (cs : Clauses) : List Bool := widthFuel (occurrences cs).length

def rowFuel (cs : Clauses) : List Bool := widthFuel cs.length

def positionFuel (cs : Clauses) : List Bool := varFuel cs ++ false :: rowFuel cs

def variableOrdinal (xs : List ℕ) (v : ℕ) : ℕ := xs.idxOf v

def matchesLiteral (xs : List ℕ) (v : ℕ) (s : Bool) (lit : Literal) : Bool :=
  decide (variableOrdinal xs lit.1 = v) && (lit.2 == s)

def defaultClause : Triple := ((0, false), (0, false), (0, false))

def dataBit (cs : Clauses) (row var : ℕ) (sign : Bool) : Bool :=
  if row < cs.length then
    let c := cs[row]?.getD defaultClause
    let xs := occurrences cs
    matchesLiteral xs var sign c.1 || matchesLiteral xs var sign c.2.1 || matchesLiteral xs var sign c.2.2
  else decide (var = 0)

end RSGPaper.EIGRawData

namespace RSGPaper.EIGRawShape

open EIGNumericRuntime EIGRawData VIGSATParser

def copies : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, input => input ++ copies n input

def literalFuel (cs : Clauses) : List Bool := false :: varFuel cs

def fieldFuel (cs : Clauses) : List Bool :=
  List.replicate 50 false ++ copies 16 (positionFuel cs) ++ copies 13 (literalFuel cs)

def siteFuel (cs : Clauses) : List Bool := positionFuel cs ++ positionFuel cs ++ [false]

def siteCount (cs : Clauses) : ℕ := powerOfTwo (siteFuel cs)

def positionCount (cs : Clauses) : ℕ := powerOfTwo (positionFuel cs ++ positionFuel cs)

def fieldCount (cs : Clauses) : ℕ := (fieldFuel cs).length

def labelCount (cs : Clauses) : ℕ := powerOfTwo (fieldFuel cs)

def kernelSize (cs : Clauses) : ℕ := siteCount cs * fieldCount cs

def wordWidth (cs : Clauses) : ℕ :=
  EIGGridCircuit.Width (positionFuel cs).length (literalFuel cs).length

def tapWidth (cs : Clauses) : ℕ := (positionFuel cs).length * 4 + 1

def lowIndex (cs : Clauses) : ℕ := wordWidth cs + tapWidth cs

def polynomialBudget (cs : Clauses) : List Bool :=
  scaleTwo 220 (budgetPower 64 (true :: cs.map (fun _ => false)))

end RSGPaper.EIGRawShape

namespace RSGPaper.EIGRawGates

open EIGRawShape EIGRawData VIGSATParser

abbrev GateCode := ℕ × ℕ × ℕ × ℕ

def andGate (r s t : ℕ) : GateCode := (0, r, s, t)

def xorGate (r s t : ℕ) : GateCode := (1, r, s, t)

def zeroGate (r : ℕ) : GateCode := (2, r, 0, 0)

def positionSlot (k tag i : ℕ) : ℕ := 19 + (i + k * tag)

def literalSlot (k l tag i : ℕ) : ℕ := 19 + (5 * k + (i + l * tag))

def positionChain (k l tag i : ℕ) : ℕ := 19 + (5 * k + (4 * l + (i + (k + 1) * tag)))

def literalChain (k l tag i : ℕ) : ℕ := 19 + (5 * k + (4 * l + (2 * (k + 1) + (i + (l + 1) * tag))))

def checksAtPosition (k l i : ℕ) : List GateCode :=
  let place := fun tag => positionSlot k tag i
  let chain := positionChain k l
  [ xorGate (place 2) (place 0) (place 1)
  , andGate (place 3) (place 0) (place 1)
  , xorGate (place 4) (place 2) (place 3)
  , andGate (chain 0 (i + 1)) (chain 0 i) (place 2)
  , andGate (chain 1 (i + 1)) (chain 1 i) (place 4) ]

def checksAtLiteral (k l i : ℕ) : List GateCode :=
  let place := fun tag => literalSlot k l tag i
  let chain := literalChain k l
  let digit := positionSlot k 1 i
  [ xorGate (place 1) 0 digit
  , andGate (place 2) (chain 0 i) digit
  , andGate (place 3) (place 2) (place 0)
  , andGate (chain 0 (i + 1)) (chain 0 i) (place 1)
  , andGate (chain 1 (i + 1)) (chain 1 i) digit
  , xorGate (chain 2 (i + 1)) (chain 2 i) (place 3) ]

def checksAtAll (k l : ℕ) : List GateCode :=
  let corner := positionChain k l 0 k
  let present := positionChain k l 1 k
  let last := literalChain k l 1 l
  let previous := literalChain k l 2 l
  let sign := positionSlot k 1 0
  [ zeroGate 4
  , xorGate (positionChain k l 0 0) 0 4
  , xorGate (positionChain k l 1 0) 0 4
  , xorGate (literalChain k l 0 0) 0 4
  , xorGate (literalChain k l 1 0) 0 4
  , zeroGate (literalChain k l 2 0)
  , xorGate 5 0 corner
  , andGate 6 present 5
  , andGate 7 6 1
  , zeroGate 7
  , xorGate 8 2 sign
  , xorGate 9 0 8
  , andGate 10 1 9
  , andGate 11 10 previous
  , xorGate 12 10 previous
  , xorGate 13 12 11
  , xorGate 14 3 13
  , andGate 15 corner 14
  , zeroGate 15
  , xorGate 16 0 3
  , andGate 17 corner last
  , andGate 18 17 16
  , zeroGate 18 ]

def checks (cs : Clauses) : List GateCode :=
  let k := (positionFuel cs).length
  let l := (literalFuel cs).length
  checksAtAll k l ++ (List.range k).flatMap (checksAtPosition k l) ++ (List.range l).flatMap (checksAtLiteral k l)

end RSGPaper.EIGRawGates

namespace RSGPaper.EIGRawPositions

open EIGNumericRuntime

def firstBit (p j : ℕ) : Bool := p.testBit j

def secondBit (k p j : ℕ) : Bool := p.testBit (k + j)

def powerAt (fuel : List Bool) (i : ℕ) : ℕ := powerOfTwo (fuel.take i)

end RSGPaper.EIGRawPositions

namespace RSGPaper.EIGRawCoefficients

open EIGNumericRuntime EIGRawData EIGRawShape EIGRawPositions VIGSATParser

def cubeBudget (cs : Clauses) : List Bool := scaleTwo 5 (budgetPower 2 (false :: cs.map (fun _ => false)))

def corners (cs : Clauses) : List ℕ := List.range (powerOfTwo (positionFuel cs))

def xorSum (xs : List Bool) : Bool := xs.foldl (fun x y => x ^^ y) false

def incidence (cs : Clauses) (n : ℕ) : Bool :=
  let l := powerOfTwo (literalFuel cs)
  let t := n % l
  dataBit cs (n / l) (t / 2) (decide (t % 2 = 1))

def pairSupport (k p c i : ℕ) : Bool :=
  let x := firstBit p i
  let y := secondBit k p i
  let b := c.testBit i
  (!x && !y) || ((x == !b) && (y == b))

def support (fuel : List Bool) (p c : ℕ) : Bool :=
  (List.range fuel.length).all (fun i => pairSupport fuel.length p c i)

def coefficient (cs : Clauses) (p : ℕ) : Bool :=
  xorSum ((corners cs).map fun c => incidence cs c && support (positionFuel cs) p c)

end RSGPaper.EIGRawCoefficients

namespace RSGPaper.EIGSparseEquations

open EIGRawCoefficients

abbrev SparseRow := List ℕ × Bool

def coefficient (indices : List ℕ) (i : ℕ) : Bool := xorSum (indices.map fun j => decide (j = i))

def dense (fuel : List Bool) (r : SparseRow) : EIGLinearSolve.Row :=
  ((List.range fuel.length).map (coefficient r.1), r.2)

def run (fuel : List Bool) (rows : List SparseRow) : Bool :=
  EIGLinearSolve.run fuel.length (rows.map (dense fuel))

end RSGPaper.EIGSparseEquations

namespace RSGPaper.EIGRawWires

open OAI.MetricKMedian.Binary EIGRawGates EIGRawShape EIGRawData EIGNumericRuntime VIGSATParser

abbrev Coordinate := ℕ × Bool

abbrev WireCode := ℕ × List ℕ × List ℕ

def zeroes (fuel : List Bool) : List Bool := fuel.map (fun _ => false)

def oneVector (fuel : List Bool) (j : ℕ) : List Bool := (List.range fuel.length).map (fun i => decide (i = j))

def basis (fuel : List Bool) (d : Coordinate) : ℕ :=
  let selected := oneVector fuel d.1
  let blank := zeroes fuel
  if d.2 then Word.value (blank ++ selected) else Word.value (selected ++ blank)

def mask (bits : List Bool) : ℕ := Word.value (bits ++ bits)

def prefixCode (fuel : List Bool) (i : ℕ) : ℕ := mask ((List.range fuel.length).map fun j => decide (j ≤ i))

def rowCode (fuel : List Bool) (l j : ℕ) : ℕ := mask (oneVector fuel (l + j))

def signCode (fuel : List Bool) : ℕ := mask (oneVector fuel 0)

def coordinates (fuel : List Bool) : List Coordinate := (List.range fuel.length).product [false, true]

def rawMarker (fuel : List Bool) (step : Coordinate) : WireCode := (basis fuel step, [0], [0])

def rawAddress (fuel : List Bool) (step target : Coordinate) : WireCode :=
  let f := positionSlot fuel.length target.2.toNat target.1
  let affine := decide (step.1 = target.1) && (step.2 == target.2)
  (basis fuel step, f :: (if affine then [0] else []), [f])

def rawCopy (fuel : List Bool) (l k : ℕ) : WireCode :=
  (prefixCode fuel k, [literalSlot fuel.length l 0 k], [3])

def rawRow (fuel : List Bool) (l i : ℕ) : WireCode := (rowCode fuel l i, [2], [2])

def rawSign (fuel : List Bool) : WireCode := (signCode fuel, [2], [2])

def wireCodes (cs : Clauses) : List WireCode :=
  let pos := positionFuel cs
  let l := (literalFuel cs).length
  let ds := coordinates pos
  ds.map (rawMarker pos) ++ ds.flatMap (fun step => ds.map (rawAddress pos step)) ++
    (List.range l).map (rawCopy pos l) ++ (List.range (rowFuel cs).length).map (rawRow pos l) ++ [rawSign pos]

end RSGPaper.EIGRawWires

namespace RSGPaper.EIGRawLabelOps

open OAI.MetricKMedian.Binary EIGRawGates EIGRawShape VIGSATParser

def evaluateGate (a b : ℕ) (g : GateCode) : Bool :=
  let out := b.testBit g.2.1
  let s := g.2.2.1
  let t := g.2.2.2
  if g.1 = 0 then (a.testBit 0 && out) ^^ (a.testBit s && b.testBit t)
  else if g.1 = 1 then a.testBit 0 && (out ^^ b.testBit s ^^ b.testBit t)
  else a.testBit 0 && out

def evalOutput (a b : ℕ) : Bool := a.testBit 0 && b.testBit 1

def flagCorrection (cs : Clauses) (a b f : ℕ) : Bool :=
  evaluateGate a b ((checks cs)[f]?.getD (zeroGate 0))

def mulBit (cs : Clauses) (a b f : ℕ) : Bool :=
  let low := lowIndex cs
  let shared := a.testBit f ^^ b.testBit f
  if f ≤ low then shared
  else if f = low + 1 then shared ^^ (a.testBit low && b.testBit low) ^^ evalOutput a b
  else shared ^^ flagCorrection cs a b (f - (low + 2))

def invBit (cs : Clauses) (a f : ℕ) : Bool :=
  let low := lowIndex cs
  let bit := a.testBit f
  if f ≤ low then bit
  else if f = low + 1 then bit ^^ a.testBit low ^^ evalOutput a a
  else bit ^^ flagCorrection cs a a (f - (low + 2))

def times (cs : Clauses) (a b : ℕ) : ℕ :=
  Word.value ((List.range (fieldCount cs)).map (mulBit cs a b))

def inverse (cs : Clauses) (a : ℕ) : ℕ :=
  Word.value ((List.range (fieldCount cs)).map (invBit cs a))

end RSGPaper.EIGRawLabelOps

namespace RSGPaper.EIGRawBasisTaps

open EIGRawCoefficients EIGRawPositions EIGRawData VIGSATParser

def originPair (k p i : ℕ) : Bool := !firstBit p i && !secondBit k p i

def supportAt (k p c root i : ℕ) : Bool :=
  if i = root then originPair k p i else pairSupport k p c i

def supportExcept (fuel : List Bool) (p c root : ℕ) : Bool :=
  (List.range fuel.length).all (supportAt fuel.length p c root)

def rawTerm (cs : Clauses) (p j : ℕ) (b : Bool) (c : ℕ) : Bool :=
  incidence cs c && (!(c.testBit j == b) && supportExcept (positionFuel cs) p c j)

def basisCoefficient (cs : Clauses) (p j : ℕ) (b : Bool) : Bool := xorSum ((corners cs).map (rawTerm cs p j b))

end RSGPaper.EIGRawBasisTaps

namespace RSGPaper.EIGRawTaps

open EIGRawShape EIGRawData EIGRawWires EIGRawBasisTaps VIGSATParser

abbrev Context := Clauses × ℕ × ℕ × ℕ

abbrev State := Context × ℕ × Bool

def drawnBit (k shift : ℕ) (d : Coordinate) : Bool := if d.2 then shift.testBit (k + d.1) else shift.testBit d.1

def advance (input : State × Coordinate) : State :=
  let s := input.1
  let d := input.2
  let cs := s.1.1
  let query := s.1.2.1
  let shift := s.1.2.2.1
  let max := s.1.2.2.2 + 1
  let suffix := s.2.1
  if drawnBit (positionFuel cs).length shift d then
    (s.1, (suffix ^^^ basis (positionFuel cs) d) % max,
      s.2.2 ^^ basisCoefficient cs (query ^^^ suffix) d.1 d.2)
  else s

def pathDirections (fuel : List Bool) : List Coordinate :=
  (List.range fuel.length).map (fun j => (j, false)) ++ (List.range fuel.length).map (fun j => (j, true))

def tapValue (cs : Clauses) (shift query : ℕ) : Bool :=
  ((pathDirections (positionFuel cs)).reverse.foldl (fun s d => advance (s, d))
    ((cs, query, shift, positionCount cs - 1), 0, false)).2.2

end RSGPaper.EIGRawTaps

namespace RSGPaper.EIGRawKernel

open EIGRawData EIGRawShape EIGRawGates EIGRawWires EIGSparseEquations VIGSATParser

def column (cs : Clauses) (i f : ℕ) : ℕ := f + fieldCount cs * i

def shiftSite (i a : ℕ) : ℕ := i % 2 + 2 * (i / 2 ^^^ a)

def wireRow (cs : Clauses) (i : ℕ) (wire : WireCode) : SparseRow :=
  ((wire.2.1.map (column cs i)) ++ (wire.2.2.map (column cs (shiftSite i wire.1))), false)

def shared (cs : Clauses) : List ℕ :=
  List.range (wordWidth cs) ++ [lowIndex cs, lowIndex cs + 1] ++
    (List.range (checks cs).length).map (fun j => lowIndex cs + 2 + j)

def sharedRow (cs : Clauses) (p f : ℕ) : SparseRow :=
  ([column cs (2 * p) f, column cs (2 * p + 1) f], false)

def tapOffset (cs : Clauses) (t : ℕ) : ℕ :=
  if t = 0 then 0 else
    let z := t - 1
    let j := z / 4
    let x := if z / 2 % 2 = 0 then 0 else basis (positionFuel cs) (j, false)
    let y := if z % 2 = 0 then 0 else basis (positionFuel cs) (j, true)
    x ^^^ y

def tapRow (cs : Clauses) (i t : ℕ) : SparseRow :=
  ([column cs i (wordWidth cs + t), column cs (shiftSite i (tapOffset cs t)) (wordWidth cs)], false)

def tapFuel (cs : Clauses) : List Bool := copies 4 (positionFuel cs) ++ [false]

def tapCodes (cs : Clauses) : List ℕ := List.range (tapFuel cs).length

def parityRow (cs : Clauses) (i : ℕ) : SparseRow :=
  (column cs i (lowIndex cs) :: ((tapCodes cs).tail.map (fun t => column cs i (wordWidth cs + t))), false)

def fixedRows (cs : Clauses) (i a : ℕ) : List SparseRow :=
  (List.range (fieldCount cs)).map (fun f => ([column cs i f], a.testBit f))

def kernelRows (cs : Clauses) : List SparseRow :=
  let positions := List.range (positionCount cs)
  let sites := List.range (siteCount cs)
  positions.flatMap (fun p => (shared cs).map (sharedRow cs p)) ++
    sites.flatMap (fun i => (wireCodes cs).map (wireRow cs i)) ++
    sites.flatMap (fun i => (tapCodes cs).map (tapRow cs i)) ++ sites.map (parityRow cs)

def columnFuel (cs : Clauses) : List Bool := (List.range (kernelSize cs)).map (fun _ => false)

def localMembership (cs : Clauses) (i a : ℕ) : Bool := run (columnFuel cs) (kernelRows cs ++ fixedRows cs i a)

def pairMembership (cs : Clauses) (i j a b : ℕ) : Bool :=
  run (columnFuel cs) (kernelRows cs ++ fixedRows cs i a ++ fixedRows cs j b)

end RSGPaper.EIGRawKernel

namespace RSGPaper.EIGRawCorrection

open OAI.MetricKMedian.Binary EIGRawKernel EIGRawLabelOps EIGRawShape EIGRawTaps VIGSATParser

def centralBit (cs : Clauses) (low high : Bool) (tap : ℕ → Bool) (f : ℕ) : Bool :=
  if decide (f = lowIndex cs) then low
  else if decide (f = lowIndex cs + 1) then high
  else if wordWidth cs ≤ f && f < lowIndex cs then tap (f - wordWidth cs)
  else false

def centralCode (cs : Clauses) (low high : Bool) (tap : ℕ → Bool) : ℕ :=
  Word.value ((List.range (fieldCount cs)).map (centralBit cs low high tap))

def baseCode (cs : Clauses) (a p : ℕ) (half : Bool) : ℕ :=
  if half then
    let before := EIGRawCoefficients.coefficient cs p
    let after := EIGRawCoefficients.coefficient cs (p ^^^ a)
    centralCode cs (after ^^ before) (!after && before) (fun t => tapValue cs a (p ^^^ tapOffset cs t))
  else 0

def swapCode (cs : Clauses) (p : ℕ) (half : Bool) : ℕ :=
  if half then centralCode cs false (EIGRawCoefficients.coefficient cs p) (fun _ => false) else 0

def correction (cs : Clauses) (a : ℕ) (flip : Bool) (i : ℕ) : ℕ :=
  let p := i / 2
  let h := decide (i % 2 = 1)
  let b := baseCode cs a p h
  if flip then times cs (swapCode cs (p ^^^ a) h) b else b

abbrev BaseInput := Clauses × ℕ × ℕ × Bool

end RSGPaper.EIGRawCorrection

namespace RSGPaper.EIGRawPin

open OAI.MetricKMedian.Binary EIGRawShape EIGRawGates EIGRawCoefficients VIGSATParser

def fixedPin (out : Bool) (f : ℕ) : Bool :=
  (decide (f = 0) || decide (f = 5) || decide (f = 9) || decide (f = 16)) ||
    (out && (decide (f = 1) || decide (f = 10) || decide (f = 12) || decide (f = 13) || decide (f = 14)))

def pinBit (k l : ℕ) (out : Bool) (f : ℕ) : Bool :=
  fixedPin out f ||
    (decide (literalSlot k l 1 0 ≤ f) && decide (f < literalSlot k l 2 0)) ||
    decide (f = positionChain k l 0 0) || decide (f = positionChain k l 1 0) ||
    (decide (literalChain k l 0 0 ≤ f) && decide (f ≤ literalChain k l 1 0))

def pinCode (cs : Clauses) : ℕ :=
  Word.value ((List.range (fieldCount cs)).map
    (pinBit (EIGRawData.positionFuel cs).length (literalFuel cs).length (coefficient cs 0)))

end RSGPaper.EIGRawPin

namespace RSGPaper.EIGRawGraph

abbrev Point := ℕ × ℕ

abbrev Side := Point × Bool

abbrev PointPair := Side × Side

abbrev Ref := ℕ × Bool

abbrev RefPair := Ref × Ref

abbrev Vertex := PointPair × RefPair

abbrev Uncolored := Vertex × ℕ

abbrev Output := Uncolored × ℕ × Bool

def pointEq (a b : Point) : Bool := decide (a.1 = b.1) && decide (a.2 = b.2)

def sideEq (a b : Side) : Bool := pointEq a.1 b.1 && (a.2 == b.2)

def refsEq (a b : Ref) : Bool := decide (a.1 = b.1) && (a.2 == b.2)

def pairEq (a b : PointPair) : Bool := sideEq a.1 b.1 && sideEq a.2 b.2

def refPairEq (a b : RefPair) : Bool := refsEq a.1 b.1 && refsEq a.2 b.2

def vertexEq (a b : Vertex) : Bool := pairEq a.1 b.1 && refPairEq a.2 b.2

def uncoloredEq (a b : Uncolored) : Bool := vertexEq a.1 b.1 && decide (a.2 = b.2)

def difference (q a b : ℕ) : ℕ := (b + q - a) % q

def refAllowed (d : ℕ) : Bool := decide (d = 0 ∨ d = 1 ∨ d = 3)

def refEdge (a b : Ref) : Bool :=
  (!a.2 && b.2 && refAllowed (difference 13 a.1 b.1)) ||
    (a.2 && !b.2 && refAllowed (difference 13 b.1 a.1))

def oriented (a b : Ref) : Bool := (a.2 == b.2) && decide (difference 13 a.1 b.1 = if a.2 then 12 else 1)

def base (a b : Vertex) : Bool :=
  ((!(a.1.1.2 == b.1.1.2) && sideEq a.1.2 b.1.2) ||
    (sideEq a.1.1 b.1.1 && !(a.1.2.2 == b.1.2.2))) && refPairEq a.2 b.2

def reference (a b : Vertex) : Bool :=
  ((refEdge a.2.1 b.2.1 && refsEq a.2.2 b.2.2) ||
    (refsEq a.2.1 b.2.1 && refEdge a.2.2 b.2.2)) && pairEq a.1 b.1

def positivePair (a b : Vertex) : PointPair := (a.1.1, b.1.1)

def negativePair (a b : Vertex) : PointPair := (b.1.2, a.1.2)

def pairMovesOne (test : PointPair → PointPair → Bool) (pin : PointPair) (a b : PointPair) : Bool :=
  ((test pin (a.1, b.1) || test pin (b.1, a.1)) && sideEq a.2 b.2) ||
    ((test pin (a.2, b.2) || test pin (b.2, a.2)) && sideEq a.1 b.1)

def refMovesOne (a b : RefPair) : Bool :=
  (refEdge a.1 b.1 && refsEq a.2 b.2) || (refEdge a.2 b.2 && refsEq a.1 b.1)

def designated (test : PointPair → PointPair → Bool) (pin : PointPair) (a b : Vertex) : Bool :=
  pairMovesOne test pin a.1 b.1 && refMovesOne a.2 b.2

def ordered (test : PointPair → PointPair → Bool) (a b : Vertex) : Bool :=
  !sideEq a.1.1 b.1.1 && test (positivePair a b) (negativePair a b) && oriented a.2.1 b.2.1 && oriented b.2.2 a.2.2

def color (test : PointPair → PointPair → Bool) (pin : PointPair) (orbitals : List PointPair) (a b : Vertex) : ℕ :=
  if base a b then 1
  else if reference a b then 2
  else if designated test pin a b then 3
  else if ordered test a b then orbitals.findIdx (test (positivePair a b)) + 4
  else if ordered test b a then orbitals.findIdx (test (positivePair b a)) + 4
  else 0

end RSGPaper.EIGRawGraph

namespace RSGPaper.EIGRawOutput

open EIGRawGraph RSGRecognition

def choices : List Bool := [false, true]

def copies (points : List Point) : List Side := points.product choices

def orbitals (points : List Point) : List PointPair :=
  ((copies points).product (copies points)).filter (fun p => !sideEq p.1 p.2)

def refs : List Ref := (List.range 13).product choices

def transporter (points : List Point) : List Vertex :=
  ((copies points).product (copies points)).product (refs.product refs)

def colorFuel (points : List Point) : List Bool := (orbitals points).map (fun _ => false) ++ [false, false, false]

def cliqueFuel (points : List Point) : List Bool :=
  let colors := colorFuel points
  let radius := colors ++ colors ++ [false]
  let vertices := ((transporter points).product radius).map (fun _ => false)
  vertices ++ vertices ++ [false]

def uncolored (points : List Point) : List Uncolored :=
  (transporter points).product (List.range (cliqueFuel points).length)

def bipFuel (points : List Point) : List Bool := false :: (uncolored points).map (fun _ => false)

def output (points : List Point) : List Output :=
  (uncolored points).product ((List.range (bipFuel points).length).product choices)

def band (fuel : List Bool) (radius delta : ℕ) : Bool :=
  ((List.range fuel.length).take (2 * radius + 1)).any (fun i => decide (difference fuel.length radius i = delta))

def uncoloredAdj (fuel : List Bool) (color : Vertex → Vertex → ℕ) (a b : Uncolored) : Bool :=
  (vertexEq a.1 b.1 && decide (a.2 ≠ b.2)) ||
    (let radius := color a.1 b.1
     decide (radius ≠ 0) && band fuel radius (difference fuel.length a.2 b.2))

def adjacency (fuel : List Bool) (color : Vertex → Vertex → ℕ) (a b : Output) : Bool :=
  !(a.2.2 == b.2.2) && (uncoloredEq a.1 b.1 || (decide (a.2.1 = b.2.1) && uncoloredAdj fuel color a.1 b.1))

variable {C : Type} in
def compile (points : C → List Point) (pin : C → PointPair) (test : C → PointPair → PointPair → Bool) (c : C) : Word :=
  VIGGraphWord.encode (output (points c))
    (adjacency (cliqueFuel (points c)) (EIGRawGraph.color (test c) (pin c) (orbitals (points c))))

end RSGPaper.EIGRawOutput

namespace RSGPaper.EIGRawSource

open EIGRawKernel EIGRawShape EIGRawLabelOps EIGRawGraph EIGRawCorrection EIGRawPin VIGSATParser

def plusSite (i j : ℕ) : ℕ := 2 * (i / 2 ^^^ j / 2) + ((i % 2) ^^^ (j % 2))

def required (cs : Clauses) (a : ℕ) (flip : Bool) (p q : Point) : ℕ :=
  times cs q.2 (inverse cs (times cs (correction cs a flip p.1) p.2))

def sourcePair (cs : Clauses) (p q : Point × Point) : Bool :=
  let a := plusSite p.1.1 q.1.1
  let position := a / 2
  let flip := decide (a % 2 = 1)
  decide (plusSite p.2.1 a = q.2.1) &&
    pairMembership cs q.1.1 q.2.1 (required cs position flip p.1 q.1) (required cs position flip p.2 q.2)

def pairTest (cs : Clauses) (p q : PointPair) : Bool :=
  if p.1.2 == p.2.2 then
    if q.1.2 == q.2.2 then sourcePair cs (p.1.1, p.2.1) (q.1.1, q.2.1) else false
  else !(q.1.2 == q.2.2)

def localCodes (cs : Clauses) : List ℕ :=
  (List.range (labelCount cs)).filter (localMembership cs 0)

def points (cs : Clauses) : List Point := (List.range (siteCount cs)).product (localCodes cs)

def pinPair (cs : Clauses) : PointPair := (((0, 0), false), ((1, pinCode cs), false))

end RSGPaper.EIGRawSource

namespace RSGPaper.EIGGraphWord

open RSGRecognition

abbrev Promise (word : Word) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
    word = graphWord G adj ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧ NoNontrivialModule G ∧
      ∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1

end RSGPaper.EIGGraphWord

namespace RSGPaper.EIGRuntime

open EIGRawSource

def compile := EIGRawOutput.compile points pinPair pairTest

def rejectInput : VIGSATParser.Clauses :=
  [((0, false), (0, false), (0, false)), ((0, true), (0, true), (0, true))]

def reduce (w : RSGRecognition.Word) : RSGRecognition.Word :=
  if VIGSATParser.canonical w then compile (VIGSATParser.parse w) else compile rejectInput

end RSGPaper.EIGRuntime


