-- Prove2me | Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb
-- name    : PPSLattice_PointAndPermuteGarb
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T22:57:51.506816+00:00
-- url     : https://prove2.me/theorems/420d865e-c6d5-5011-9ead-1953a564fc5a
-- title:
--   Point-and-permute garbling on a programmable public topology
-- statement:
--   A concrete public-parameter garbling scheme from a family of functions used to mask gate rows. The construction compiles the mission’s NAND circuits to a fixed topology, uses port-separated calls to mask rows, and derives the output width from the raw garbled circuit length.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, point-and-permute construction, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12. Mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_b3.hex_fa.Def_PPSLattice_PublicGarb
import Definitions.hex_eb.hex_c4.Def_PPSLattice_circSize
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist

set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity

namespace PPSLattice.FixedTopology

/-- Gates in the WW24 fixed-topology model have fixed input wires and programmable truth tables.
The gate list itself determines consecutive output wire numbers. -/
structure Gate where
  left : ℕ
  right : ℕ
  table : Bool → Bool → Bool

def shape (gs : List Gate) : List (ℕ × ℕ) := gs.map fun g => (g.left,g.right)

def step (w : Str) (g : Gate) : Str :=
  w ++ [g.table (w.getD g.left false) (w.getD g.right false)]

def run (w : Str) (gs : List Gate) : Str := gs.foldl step w

def advance (i : Option ℕ) : Option ℕ := i.bind fun
  | 0 => none
  | n+1 => some n

/-- Compile a selector over a fixed list of wires. Only the truth table at the selected
position reads the first input. Every other step copies the previous accumulator. -/
def selectSteps (base : ℕ) : List ℕ → Option ℕ → List Gate
  | [], _ => []
  | w :: ws, i => ⟨w, base, fun a b => if i = some 0 then a else b⟩ ::
    selectSteps (base+1) ws (advance i)

/-- Start every selector at false so any absent wire has the mission's default value. -/
def select (base : ℕ) (ws : List ℕ) (i : ℕ) : List Gate :=
  ⟨0,0,fun _ _ => false⟩ :: selectSteps base ws (some i)

def read (tape : Str) (ws : List ℕ) : Str := ws.map fun j => tape.getD j false

def nextWire (base : ℕ) (ws : List ℕ) : ℕ := base + 2*(ws.length+1)

def padStep (raw : Str) (g : Option (ℕ × ℕ)) : Str :=
  raw ++ [match g with
    | none => false
    | some (a,b) => !(raw.getD a false && raw.getD b false)]

/-- Evaluate two public selector blocks before one programmable gate. A padded original
gate appends false, matching the result of reading a wire after the raw circuit ends. -/
def compileGate (base : ℕ) (ws : List ℕ) (g : Option (ℕ × ℕ)) : List Gate :=
  let p := g.getD (0,0)
  select base ws p.1 ++ select (base + ws.length+1) ws p.2 ++
    [⟨base + ws.length, base + ws.length+1+ws.length,
      fun a b => if g.isSome then !(a && b) else false⟩]

/-- Compile any list of real/padded gates, tracking where each original wire lives in the
expanded tape. Both output components have shape independent of the gate values. -/
def compileGates (base : ℕ) (ws : List ℕ) :
    List (Option (ℕ × ℕ)) → List Gate × List ℕ
  | [] => ([], ws)
  | g :: gs =>
    let here := compileGate base ws g
    let k := nextWire base ws
    let tail := compileGates (k+1) (ws ++ [k]) gs
    (here ++ tail.1, tail.2)

/-- Output selectors copy the requested wires into a fixed list of fresh output positions. -/
def compileOutputs (base : ℕ) (ws : List ℕ) : List ℕ → List Gate × List ℕ
  | [] => ([], [])
  | j :: js =>
    let k := base+ws.length
    let tail := compileOutputs (k+1) ws js
    (select base ws j ++ tail.1, k :: tail.2)

def padded (s : ℕ) (gs : List (ℕ × ℕ)) : List (Option (ℕ × ℕ)) :=
  (gs.take s).map some ++ List.replicate (s-gs.length) none

/-- The public fixed-topology compilation. The input width and gate budget fix the
intermediate wire allocation, and the output width fixes the number of final selectors. -/
def compile (ell s : ℕ) (C : RestrictedDec.Circuit) : List Gate × List ℕ :=
  let r := compileGates ell (List.range ell) (padded s C.gates)
  let o := compileOutputs (ell+r.1.length) r.2 C.outs
  (r.1 ++ o.1,o.2)

def sameTopology (F : List Gate × List ℕ) : List (ℕ × ℕ) × List ℕ := (shape F.1,F.2)

/-- Gate count with zero outputs; every output adds the same selector width. -/
def baseGateCount (ell s : ℕ) : ℕ := (compile ell s ⟨[],[]⟩).1.length

/-- With the public context taken from the garbled input, the evaluator can read the
output width from the WW24 raw garbling length, without fixed marker bits in that word. -/
def garbledLength (lam ell s m : ℕ) : ℕ :=
  lam + 4*(lam+1)*(baseGateCount ell s+(ell+s+1)*m) + m

def decodeOutputWidth (lam ell s len : ℕ) : ℕ :=
  (len-(lam+4*(lam+1)*baseGateCount ell s)) / (4*(lam+1)*(ell+s+1)+1)

/-- Each gate only references inputs and earlier gate outputs. -/
def WellScoped (base : ℕ) : List Gate → Prop
  | [] => True
  | g :: gs => g.left < base ∧ g.right < base ∧ WellScoped (base+1) gs

end PPSLattice.FixedTopology

namespace PPSLattice.GarbRows

abbrev Label (n : ℕ) := Fin n → Bool

abbrev Row := Bool × Bool

abbrev Table (n : ℕ) := Row → Label n

/-- The circuit nonce, gate number, row, and input port jointly identify a PRF call.
The port distinguishes the two pads even when both inputs use the same wire. -/
def padAddress (nonce : Str) (g : ℕ) (row : Row) (port : Bool) : Str :=
  BeyondDS.tup [nonce, encNat g, [row.1,row.2,port]]

def xorLabel {n : ℕ} (a b : Label n) : Label n := fun i => xor (a i) (b i)

/-- One row contains the masked selected label. The other rows are independent random words. -/
def fill {n : ℕ} (r : Row) (mask : Label n)
    (selected : Label n) (other : {q : Row // q ≠ r} → Label n) : Table n :=
  fun q => if h : q = r then xorLabel selected mask else other ⟨q,h⟩

/-- Given all earlier selected labels, a simulated gate chooses its reachable row and
mask, then updates the simulator state using the fresh selected output label. -/
structure SimGate (σ : Type) (n : ℕ) where
  row : σ → Row
  mask : σ → Label n
  push : σ → Label n → σ

/-- Simulate a sequence of gate tables and form the final output mask using a
fresh independent uniform requested output. -/
noncomputable def blindTrace {σ : Type} {n m : ℕ} (last : σ → Label m) :
    List (SimGate σ n) → σ → PMF (List (Table n) × Label m)
  | [], state =>
    (PMF.uniformOfFintype (Label m)).map (fun y => ([], xorLabel y (last state)))
  | g :: gs, state =>
    let r := g.row state
    let mask := g.mask state
    (PMF.uniformOfFintype (Label n)).bind fun u =>
      (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label n)).bind fun others =>
        (blindTrace last gs (g.push state u)).map (fun b => (fill r mask u others :: b.1,b.2))

/-- Independent uniform gate tables followed by an independent uniform output mask. -/
noncomputable def uniformTrace (n m : ℕ) : ℕ → PMF (List (Table n) × Label m)
  | 0 => (PMF.uniformOfFintype (Label m)).map (fun y => ([], y))
  | l+1 => (PMF.uniformOfFintype (Table n)).bind fun t =>
    (uniformTrace n m l).map (fun b => (t::b.1,b.2))

/-- Each wire has two independently samplable seeds and a permutation bit. -/
structure WireKeys (n : ℕ) where
  key : Bool → Label n
  flip : Bool

def wireLabel {n : ℕ} (K : WireKeys n) (b : Bool) : Label (n+1) :=
  Fin.lastCases (xor b K.flip) (K.key b)

def seed {n : ℕ} (l : Label (n+1)) : Label n := fun i => l i.castSucc

def color {n : ℕ} (l : Label (n+1)) : Bool := l (Fin.last n)

def row {n : ℕ} (a b : Label (n+1)) : Row := (color a, color b)

abbrev PRFFunction (n : ℕ) := Label n → Str → Label (n+1)

/-- The two row pads use separate port tags under the exact same public address convention. -/
def pad {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (a b : Label (n+1)) : Label (n+1) :=
  xorLabel (F (seed a) (padAddress nonce number (row a b) false))
    (F (seed b) (padAddress nonce number (row a b) true))

def realTable {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (L R O : WireKeys n) (f : Bool → Bool → Bool) : Table (n+1) :=
  fun r =>
    let a := xor r.1 L.flip
    let b := xor r.2 R.flip
    xorLabel (wireLabel O (f a b)) (pad F nonce number (wireLabel L a) (wireLabel R b))

def evalTable {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ)
    (T : Table (n+1)) (a b : Label (n+1)) : Label (n+1) :=
  xorLabel (T (row a b)) (pad F nonce number a b)

/-- Tag each clear wire with its seed and permutation bit at its circuit wire index. -/
def tapeLabels {n : ℕ} (K : ℕ → WireKeys n) (w : Str) : List (Label (n+1)) :=
  w.mapIdx fun i b => wireLabel (K i) b

def realTables {n : ℕ} (F : PRFFunction n) (nonce : Str) (number base : ℕ)
    (K : ℕ → WireKeys n) : List FixedTopology.Gate → List (Table (n+1))
  | [] => []
  | g :: gs =>
    realTable F nonce number (K g.left) (K g.right) (K base) g.table ::
      realTables F nonce (number+1) (base+1) K gs

/-- Evaluation uses only the publicly fixed wiring and the serialized gate tables. -/
def evalTables {n : ℕ} (F : PRFFunction n) (nonce : Str) (number : ℕ) :
    List (ℕ × ℕ) → List (Table (n+1)) → List (Label (n+1)) → List (Label (n+1))
  | (l,r) :: gs, t :: ts, w =>
    let a := w.getD l (fun _ => false)
    let b := w.getD r (fun _ => false)
    evalTables F nonce (number+1) gs ts (w ++ [evalTable F nonce number t a b])
  | _, _, w => w

def realOutputMasks {n : ℕ} (K : ℕ → WireKeys n) (outs : List ℕ) : Str :=
  outs.map fun j => (K j).flip

def evalOutputs {n : ℕ} (w : List (Label (n+1))) (outs : List ℕ) (masks : Str) : Str :=
  (outs.zip masks).map fun (j,b) => xor (color (w.getD j (fun _ => false))) b

/-- The topology used by the evaluator is determined only by the public widths and gate
budget. Using an arbitrary dummy circuit gives the same topology as the actual circuit. -/
def publicTopology (ell s m : ℕ) : List (ℕ × ℕ) × List ℕ :=
  FixedTopology.sameTopology (FixedTopology.compile ell s ⟨[], List.replicate m 0⟩)

private def rowToFin : Row ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

def tableBits (n : ℕ) : Table n ≃ Label (4*n) :=
  (Equiv.curry Row (Fin n) Bool).symm.trans
    (Equiv.arrowCongr ((Equiv.prodCongr rowToFin (Equiv.refl _)).trans finProdFinEquiv) (Equiv.refl _))

def tableWord {n : ℕ} (T : Table n) : Str := List.ofFn (tableBits n T)

def encodeTrace {n m : ℕ} (t : List (Table n) × Label m) : Str :=
  t.1.flatMap tableWord ++ List.ofFn t.2

/-- Simulate the same gate steps with a fixed requested output. The final output mask
is chosen to make the particular garbled input evaluate to that output. -/
noncomputable def traceFor {σ : Type} {n m : ℕ} (last : σ → Label m) (y : Label m) :
    List (SimGate σ n) → σ → PMF (List (Table n) × Label m)
  | [], state => PMF.pure ([],xorLabel y (last state))
  | g :: gs, state =>
    let r := g.row state
    let mask := g.mask state
    (PMF.uniformOfFintype (Label n)).bind fun u =>
      (PMF.uniformOfFintype ({q : Row // q ≠ r} → Label n)).bind fun other =>
        (traceFor last y gs (g.push state u)).map (fun b => (fill r mask u other :: b.1,b.2))

abbrev SimState (n : ℕ) := Str × List (Label (n+1))

def simGate {n : ℕ} (F : PRFFunction n) (number : ℕ) (wires : ℕ × ℕ) :
    SimGate (SimState n) (n+1) where
  row st :=
    row (st.2.getD wires.1 (fun _ => false)) (st.2.getD wires.2 (fun _ => false))
  mask st :=
    pad F st.1 number (st.2.getD wires.1 (fun _ => false)) (st.2.getD wires.2 (fun _ => false))
  push st fresh := (st.1, st.2 ++ [fresh])

def simOutput {n : ℕ} (outs : List ℕ) (state : SimState n) : Label outs.length :=
  fun i => color (state.2.getD (outs[i.val]) (fun _ => false))

/-- The raw bitstring simulated garbling for a public topology and fixed target word. -/
noncomputable def simBits {n : ℕ} (F : PRFFunction n) (wiring : List (ℕ × ℕ))
    (outs : List ℕ) (taggedInput : List (Label (n+1))) (y : Label outs.length) : PMF Str :=
  (AvgPHETH.uniformDist n).bind fun nonce =>
    (traceFor (simOutput outs) y (wiring.mapIdx (simGate F)) (nonce,taggedInput)).map
      (fun z => nonce ++ encodeTrace z)

def readLabel (n : ℕ) (raw : Str) : Label n := fun i => raw.getD i.val false

def readTables (n : ℕ) : ℕ → Str → List (Table n)
  | 0, _ => []
  | k+1, raw => (tableBits n).symm (readLabel (4*n) raw) :: readTables n k (raw.drop (4*n))

/-- Raw WW24 payload with no fixed framing bits in the garbled circuit. -/
def realBits {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (ell s : ℕ) (C : RestrictedDec.Circuit) : Str :=
  let c := FixedTopology.compile ell s C
  nonce ++ ((realTables F nonce 0 ell K c.1).flatMap tableWord ++ realOutputMasks K c.2)

/-- The raw evaluator reads the length of the circuit payload and derives the exact output
width. It needs the three public parameters and tagged input, which can travel together. -/
def evalBits {n : ℕ} (F : PRFFunction n) (ell s : ℕ)
    (taggedInput : List (Label (n+1))) (ciphertext : Str) : Str :=
  let m := FixedTopology.decodeOutputWidth n ell s ciphertext.length
  let T := publicTopology ell s m
  let nonce := ciphertext.take n
  let raw := ciphertext.drop n
  let tables := readTables (n+1) T.1.length raw
  let masks := raw.drop (4*(n+1)*T.1.length)
  evalOutputs (evalTables F nonce 0 T.1 tables taggedInput) T.2 masks

abbrev PRFFamily := (n : ℕ) → PRFFunction n

def rawKey (n : ℕ) (raw : Str) (j : ℕ) : WireKeys n where
  key b i := raw.getD ((2*n+1)*j+(if b then n else 0)+i.val) false
  flip := raw.getD ((2*n+1)*j+2*n) false

def fullKey (n ell : ℕ) (raw internal : Str) (j : ℕ) : WireKeys n :=
  if j < ell then rawKey n raw j else rawKey n internal (j-ell)

def encodeInput (n ell s : ℕ) (tagged : List (Label (n+1))) : Str :=
  BeyondDS.tup [encNat n,encNat ell,encNat s,BeyondDS.tup (tagged.map List.ofFn)]

def inputBits (n s ell : ℕ) (raw x : Str) : Str :=
  encodeInput n ell s (tapeLabels (rawKey n raw) x)

def bitsEvalUsing (F : PRFFamily) (n ell s : ℕ) (labelWord ciphertext : Str) : Str :=
  let labels := (BeyondDS.untup labelWord).map (readLabel (n+1))
  evalBits (F n) ell s labels ciphertext

def bitsEval (F : PRFFamily) (ciphertext input : Str) : Str :=
  let fs := BeyondDS.untup input
  let n := BeyondDS.decNat (fs.getD 0 [])
  let ell := BeyondDS.decNat (fs.getD 1 [])
  let s := BeyondDS.decNat (fs.getD 2 [])
  bitsEvalUsing F n ell s (fs.getD 3 []) ciphertext

noncomputable def circuitLaw (F : PRFFamily) (n s ell : ℕ) (raw : Str) (C : RestrictedDec.Circuit) : PMF Str :=
  let gates := (FixedTopology.compile ell s C).1.length
  (AvgPHETH.uniformDist n).bind fun nonce =>
    (AvgPHETH.uniformDist ((2*n+1)*gates)).map fun internal =>
      realBits (F n) nonce (fullKey n ell raw internal) ell s C

noncomputable def simulatorLaw (F : PRFFamily) (n s ell : ℕ) (raw x y : Str) : PMF Str :=
  let topology := publicTopology ell s y.length
  simBits (F n) topology.1 topology.2 (tapeLabels (rawKey n raw) x) (readLabel topology.2.length y)

/-- The concrete WW24-style construction in the exact public-parameter interface.
Gate masks use port-separated PRF calls. -/
noncomputable def publicScheme (F : PRFFamily) : PublicGarb where
  setup n _ ell := AvgPHETH.uniformDist ((2*n+1)*ell)
  inpGarb := inputBits
  circGarb := circuitLaw F
  eval := bitsEval F
  sim := simulatorLaw F
  glen n s ell m := FixedTopology.garbledLength n ell s m

end PPSLattice.GarbRows


