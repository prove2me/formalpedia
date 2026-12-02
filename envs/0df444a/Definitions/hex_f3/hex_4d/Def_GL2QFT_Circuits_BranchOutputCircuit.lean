-- Prove2me | Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit
-- name    : GL2QFT_Circuits_BranchOutputCircuit
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T11:26:39.336486+00:00
-- url     : https://prove2.me/theorems/f34dfa46-d508-5b1b-bcf5-b71f4db32a20
-- title:
--   Explicit reversible circuit for branch character arguments
-- statement:
--   An explicit Clifford+T circuit for the branch-output coefficient program. Base-field elements use r polynomial-basis digits, each stored in labW bits. A fixed sequence of sixteen additions, subtractions, products and q−2 powers computes the coefficient formula. Two zero tests and a Boolean OR select the exceptional cases, including characteristic two. Controlled copies write the character arguments and their labels, and reversing the computation clears every temporary wire. The file contains the gate constructors and layouts; correctness and size bounds are separate theorems.
-- source:
--   Quantum Fourier transform toolbox mission; GL2QFT.Circuits.branchOutputBaseProgram_uniform. Base-field arithmetic adapted from accepted Prove2Me submission b21c5de7-7614-4c40-845e-0dfba8fad98f (dmitry, Apache-2.0).

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_e8.hex_90.Def_GL2QFT_Circuits_BranchOutputProgram

/-! Explicit reversible gate program for branch character arguments.
The modular and polynomial-basis arithmetic routines are adapted from
Prove2Me contributor dmitry (Apache-2.0), accepted submission
b21c5de7-7614-4c40-845e-0dfba8fad98f. Correctness is proved separately.
-/
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates
open GL2QFT.Circuits.BranchOutputProgram


namespace BaseFieldProgramCoreRL

def tdg {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i, .s i, .t i]

def ccx3Mid : List (Instr 3) :=
  [.h 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .cnot 1 2 (by decide)] ++ tdg 2 ++
  [.cnot 0 2 (by decide), .t 2, .h 2]

def ccx3 : List (Instr 3) :=
  ccx3Mid ++ [.t 1, .cnot 0 1 (by decide), .t 0] ++ tdg 1 ++ [.cnot 0 1 (by decide)]

def wire3 {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n :=
  ⟨![i, j, k], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

abbrev Op := ℕ × ℕ × ℕ × ℕ

@[reducible] def opX (i : ℕ) : Op := (0, i, 0, 0)

@[reducible] def opCnot (c t : ℕ) : Op := (1, c, t, 0)

@[reducible] def opCcx (a b c : ℕ) : Op := (2, a, b, c)

def evalOp (op : Op) (s : ℕ → Bool) : ℕ → Bool :=
  if op.1 = 0 then Function.update s op.2.1 (!s op.2.1)
  else if op.1 = 1 then Function.update s op.2.2.1 (xor (s op.2.2.1) (s op.2.1))
  else if op.1 = 2 then Function.update s op.2.2.2 (xor (s op.2.2.2) (s op.2.1 && s op.2.2.1))
  else s

def evalOps (ops : List Op) (s : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun st op => evalOp op st) s

def ValidOp (W : ℕ) (op : Op) : Prop :=
  (op.1 = 0 ∧ op.2.1 < W) ∨
  (op.1 = 1 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1) ∨
  (op.1 = 2 ∧ op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
    op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2)

def opTarget (op : Op) : ℕ :=
  if op.1 = 0 then op.2.1 else if op.1 = 1 then op.2.2.1 else op.2.2.2

def opAllWires (P : ℕ → Prop) (op : Op) : Prop :=
  (op.1 = 0 ∧ P op.2.1) ∨
  (op.1 = 1 ∧ P op.2.1 ∧ P op.2.2.1) ∨
  (op.1 = 2 ∧ P op.2.1 ∧ P op.2.2.1 ∧ P op.2.2.2)

def expandOp (W : ℕ) (op : Op) : List (Instr W) :=
  if op.1 = 0 then
    if hi : op.2.1 < W then [.x ⟨op.2.1, hi⟩] else []
  else if op.1 = 1 then
    if hct : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.1 ≠ op.2.2.1 then
      [.cnot ⟨op.2.1, hct.1⟩ ⟨op.2.2.1, hct.2.1⟩ (fun h => hct.2.2 (congrArg Fin.val h))]
    else []
  else if op.1 = 2 then
    if habc : op.2.1 < W ∧ op.2.2.1 < W ∧ op.2.2.2 < W ∧
        op.2.1 ≠ op.2.2.1 ∧ op.2.1 ≠ op.2.2.2 ∧ op.2.2.1 ≠ op.2.2.2 then
      mapCirc (wire3 ⟨op.2.1, habc.1⟩ ⟨op.2.2.1, habc.2.1⟩ ⟨op.2.2.2, habc.2.2.1⟩
        (fun h => habc.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.1 (congrArg Fin.val h))
        (fun h => habc.2.2.2.2.2 (congrArg Fin.val h))) ccx3
    else []
  else []

def compileOps (W : ℕ) (ops : List Op) : List (Instr W) :=
  ops.flatMap (expandOp W)

def toInf {W : ℕ} (q : Qubits W) : ℕ → Bool := fun k => if hk : k < W then q ⟨k, hk⟩ else false

def ofInf {W : ℕ} (s : ℕ → Bool) : Qubits W := fun i => s i.val

def rangeFuel (fuel : List ℕ) (n : ℕ) : List ℕ :=
  fuel.filter (fun i => decide (i < n))

def cnotCopyOps (fuel : List ℕ) (src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCnot (src + i) (dst + i))

def ctrlCopyOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opCcx ctrl (src + i) (dst + i))

def ctrlCopyInvOps (fuel : List ℕ) (ctrl src dst len : ℕ) : List Op :=
  [opX ctrl] ++ ctrlCopyOps fuel ctrl src dst len ++ [opX ctrl]

def swapRangeOps (fuel : List ℕ) (a b len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i => [opCnot (a + i) (b + i), opCnot (b + i) (a + i), opCnot (a + i) (b + i)])

def initConstOps (fuel : List ℕ) (dst val len : ℕ) : List Op :=
  ((rangeFuel fuel len).filter (fun i => val.bits[i]?.getD false)).map (fun i => opX (dst + i))

def flipRangeOps (fuel : List ℕ) (dst len : ℕ) : List Op :=
  (rangeFuel fuel len).map (fun i => opX (dst + i))

def rippleAddOps (fuel : List ℕ) (a b d c len : ℕ) : List Op :=
  (rangeFuel fuel len).flatMap (fun i =>
    [opCnot (a + i) (d + i), opCnot (b + i) (d + i),
     opCcx (a + i) (b + i) (c + i + 1), opCcx (d + i) (c + i) (c + i + 1),
     opCnot (c + i) (d + i)])

def modReduceComp (fuel : List ℕ) (sOff scr K L : ℕ) : List Op :=
  initConstOps fuel scr K L ++ rippleAddOps fuel sOff scr (scr + L) (scr + 2 * L) L

def modReduceCopy (fuel : List ℕ) (xDst sOff scr L : ℕ) : List Op :=
  ctrlCopyOps fuel (scr + 3 * L) (scr + L) xDst L ++ ctrlCopyInvOps fuel (scr + 3 * L) sOff xDst L

def modReduceOps (fuel : List ℕ) (xDst sOff scr K L : ℕ) : List Op :=
  modReduceComp fuel sOff scr K L ++ modReduceCopy fuel xDst sOff scr L ++ (modReduceComp fuel sOff scr K L).reverse

def modAddOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  let comp := rippleAddOps fuel aOff bOff scr (scr + L) L
  let copy := modReduceOps fuel dst scr (scr + 2 * L + 1) K L
  comp ++ copy ++ comp.reverse

def modSubComp (fuel : List ℕ) (aOff bOff scr M L : ℕ) : List Op :=
  initConstOps fuel scr M L ++ rippleAddOps fuel scr aOff (scr + L) (scr + 2 * L) L ++
  cnotCopyOps fuel bOff (scr + 3 * L + 1) L ++ flipRangeOps fuel (scr + 3 * L + 1) L ++
  [opX (scr + 5 * L + 1)] ++ rippleAddOps fuel (scr + L) (scr + 3 * L + 1) (scr + 4 * L + 1) (scr + 5 * L + 1) L

def modSubOps (fuel : List ℕ) (aOff bOff dst scr M K L : ℕ) : List Op :=
  modSubComp fuel aOff bOff scr M L ++ modReduceOps fuel dst (scr + 4 * L + 1) (scr + 6 * L + 2) K L ++
  (modSubComp fuel aOff bOff scr M L).reverse

def allZeroLoop (accStart idx : ℕ) : List ℕ → List Op
  | [] => []
  | w :: ws => opCcx (accStart + idx) w (accStart + idx + 1) :: allZeroLoop accStart (idx + 1) ws

def allZeroInner (ws : List ℕ) (accStart : ℕ) : List Op :=
  match ws with
  | [] => []
  | w :: rest => ws.map opX ++ [opCnot w accStart] ++ allZeroLoop accStart 0 rest

def allZeroFlagOps (ws : List ℕ) (accStart flag : ℕ) : List Op :=
  match ws with
  | [] => [opX flag]
  | w :: rest =>
    let comp := allZeroInner (w :: rest) accStart
    comp ++ [opCnot (accStart + rest.length) flag] ++ comp.reverse

def muxCopyOps (fuel : List ℕ) (ctrl aOff bOff dst len : ℕ) : List Op :=
  ctrlCopyOps fuel ctrl aOff dst len ++ [opX ctrl] ++ ctrlCopyOps fuel ctrl bOff dst len ++ [opX ctrl]

def polyEvalFq (D : FieldData) (v : ℕ → ℕ) : D.Fq :=
  ∑ j ∈ Finset.range D.r, ((v j : ℕ) : D.Fq) * (AdjoinRoot.root D.f) ^ j

def modMulScrW (L : ℕ) : ℕ := 3 * L * L + 8 * L + 2

def modMulStepOps (fuel : List ℕ) (aOff scr K L j : ℕ) : List Op :=
  let accBase := scr
  let dblBase := scr + (L + 1) * L
  let sumBase := scr + 2 * (L + 1) * L
  let tmp := scr + (3 * L + 2) * L
  let mScr := scr + (3 * L + 3) * L
  modAddOps fuel (accBase + j * L) (dblBase + j * L) (sumBase + j * L) mScr K L ++
  muxCopyOps fuel (aOff + j) (sumBase + j * L) (accBase + j * L) (accBase + (j + 1) * L) L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L ++
  modAddOps fuel (dblBase + j * L) tmp (dblBase + (j + 1) * L) mScr K L ++
  cnotCopyOps fuel (dblBase + j * L) tmp L

def modMulPComp (fuel : List ℕ) (aOff bOff scr K L : ℕ) : List Op :=
  cnotCopyOps fuel bOff (scr + (L + 1) * L) L ++
  (rangeFuel fuel L).flatMap (modMulStepOps fuel aOff scr K L)

def modMulPOps (fuel : List ℕ) (aOff bOff dst scr K L : ℕ) : List Op :=
  modMulPComp fuel aOff bOff scr K L ++
  cnotCopyOps fuel (scr + L * L) dst L ++
  (modMulPComp fuel aOff bOff scr K L).reverse

def fqAddOps (fuel : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modAddOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr K L)

def fqSubOps (fuel : List ℕ) (r aOff bOff dst scr M K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modSubOps fuel (aOff + j * L) (bOff + j * L) (dst + j * L) scr M K L)

def fqScalarMulOps (fuel : List ℕ) (r cOff bOff dst scr K L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => modMulPOps fuel cOff (bOff + j * L) (dst + j * L) scr K L)

def fqMulXScrW (r L : ℕ) : ℕ := 3 * (r * L) + modMulScrW L

def fqMulXComp (fuel : List ℕ) (negF : List ℕ) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  (rangeFuel fuel r).flatMap (fun j => initConstOps fuel (scr + j * L) (negF[j]?.getD 0) L) ++
  fqScalarMulOps fuel r (xOff + (r - 1) * L) scr (scr + R) (scr + 3 * R) K L ++
  cnotCopyOps fuel (scr + R) (scr + 2 * R) L ++
  (rangeFuel fuel (r - 1)).flatMap (fun j =>
    modAddOps fuel (xOff + j * L) (scr + R + (j + 1) * L) (scr + 2 * R + (j + 1) * L) (scr + 3 * R) K L)

def fqMulXOps (fuel : List ℕ) (negF : List ℕ) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulXComp fuel negF r xOff scr K L ++
  cnotCopyOps fuel (scr + 2 * R) dst R ++
  (fqMulXComp fuel negF r xOff scr K L).reverse

def fqMulScrW (r L : ℕ) : ℕ := (3 * r + 1) * (r * L) + fqMulXScrW r L

def fqMulComp (fuel : List ℕ) (negF : List ℕ) (r aOff bOff scr K L : ℕ) : List Op :=
  let R := r * L
  let accBase := scr
  let shiftBase := scr + (r + 1) * R
  let termBase := scr + (2 * r + 1) * R
  let subScr := scr + (3 * r + 1) * R
  (rangeFuel fuel r).flatMap fun k =>
    fqMulXOps fuel negF r (accBase + k * R) (shiftBase + k * R) subScr K L ++
    fqScalarMulOps fuel r (aOff + (r - 1 - k) * L) bOff (termBase + k * R) subScr K L ++
    fqAddOps fuel r (shiftBase + k * R) (termBase + k * R) (accBase + (k + 1) * R) subScr K L

def fqMulOps (fuel : List ℕ) (negF : List ℕ) (r aOff bOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  fqMulComp fuel negF r aOff bOff scr K L ++
  cnotCopyOps fuel (scr + r * R) dst R ++
  (fqMulComp fuel negF r aOff bOff scr K L).reverse

def fqPowScrW (E r L : ℕ) : ℕ := 2 * (E + 1) * (r * L) + fqMulScrW r L

def fqPowComp (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  let sqBase := scr
  let resBase := scr + (E + 1) * R
  let subScr := scr + 2 * (E + 1) * R
  cnotCopyOps fuel xOff sqBase R ++
  [opX resBase] ++
  (rangeFuel fuel E).flatMap fun t =>
    fqMulOps fuel negF r (sqBase + t * R) (sqBase + t * R) (sqBase + (t + 1) * R) subScr K L ++
    (if expBits[t]?.getD false then
      fqMulOps fuel negF r (resBase + t * R) (sqBase + t * R) (resBase + (t + 1) * R) subScr K L
     else cnotCopyOps fuel (resBase + t * R) (resBase + (t + 1) * R) R)

def fqPowOps (fuel : List ℕ) (negF : List ℕ) (expBits : List Bool) (r xOff dst scr K L : ℕ) : List Op :=
  let R := r * L
  let E := expBits.length
  fqPowComp fuel negF expBits r xOff scr K L ++
  cnotCopyOps fuel (scr + (E + 1 + E) * R) dst R ++
  (fqPowComp fuel negF expBits r xOff scr K L).reverse

def negFList (D : FieldData) : List ℕ :=
  (List.range D.r).map fun j => (D.p - (D.f.coeff j).val) % D.p

def hornerRec (D : FieldData) (u v : ℕ → ℕ) : ℕ → D.Fq
  | 0 => 0
  | k + 1 => hornerRec D u v k * AdjoinRoot.root D.f + ((u (D.r - 1 - k) : ℕ) : D.Fq) * polyEvalFq D v

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

end BaseFieldProgramCoreRL


namespace BranchOutputArithmeticRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

inductive Instruction
  | add (a b : ℕ) | sub (a b : ℕ) | mul (a b : ℕ) | power (a : ℕ)
  deriving DecidableEq

def program : List Instruction :=
  [.add 2 0, .mul 5 1, .mul 3 6, .mul 5 5, .mul 1 1, .mul 4 9,
   .sub 8 7, .add 11 10, .power 12, .power 5, .mul 3 1, .sub 5 15,
   .mul 16 13, .sub 2 17, .mul 1 13, .sub 0 2]

def wordSize (D : FieldData) := D.r*D.labW

def wordAt (D : FieldData) (start t : ℕ) := start+t*wordSize D

def scratchSize (D : FieldData) :=
  max (9*D.labW+3) (fqPowScrW (D.q-2).bits.length D.r D.labW)

def Ready (D : FieldData) (N : ℕ) :=
  max (wordSize D) (max (max D.r D.labW) (D.q-2).bits.length) ≤ N

def stage (D : FieldData) (fuel : List ℕ) (start scr n : ℕ) : Instruction → List Op
  | .add a b => fqAddOps fuel D.r (wordAt D start a) (wordAt D start b)
      (wordAt D start n) scr (2^D.labW-D.p) D.labW
  | .sub a b => fqSubOps fuel D.r (wordAt D start a) (wordAt D start b)
      (wordAt D start n) scr D.p (2^D.labW-D.p) D.labW
  | .mul a b => fqMulOps fuel (negFList D) D.r (wordAt D start a) (wordAt D start b)
      (wordAt D start n) scr (2^D.labW-D.p) D.labW
  | .power a => fqPowOps fuel (negFList D) (D.q-2).bits D.r (wordAt D start a)
      (wordAt D start n) scr (2^D.labW-D.p) D.labW

def command (j : ℕ) : Instruction := program[j]?.getD (.power 0)

def execPrefix (D : FieldData) (fuel : List ℕ) (start scr m : ℕ) :=
  (List.range m).flatMap (fun j=>stage D fuel start scr (5+j) (command j))

end BranchOutputArithmeticRL


namespace BranchOutputRegistersRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

def writeWord (fuel vals : List ℕ) (r off L : ℕ) :=
  (rangeFuel fuel r).flatMap (fun j=>initConstOps fuel (off+j*L) (vals[j]?.getD 0) L)

def fieldDigits (D : FieldData) (x : D.Fq) := (List.range D.r).map (D.digit x)

def initOps (D : FieldData) (fuel : List ℕ) (aIn bIn start : ℕ) :=
  cnotCopyOps fuel aIn (wordAt D start 0) (wordSize D) ++
  cnotCopyOps fuel bIn (wordAt D start 1) (wordSize D) ++
  writeWord fuel (fieldDigits D 1) D.r (wordAt D start 2) D.labW ++
  writeWord fuel (fieldDigits D (D.F.coeff 1)) D.r (wordAt D start 3) D.labW ++
  writeWord fuel (fieldDigits D (D.F.coeff 0)) D.r (wordAt D start 4) D.labW

end BranchOutputRegistersRL


namespace BranchOutputFlagsRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

def wordWires (fuel : List ℕ) (off R : ℕ) := (rangeFuel fuel R).map (off+·)

def pairWires (fuel : List ℕ) (a b R : ℕ) := wordWires fuel a R ++ wordWires fuel b R

def selectorOps (tag f : ℕ) : List Op :=
  [opCnot f (f+2),opCnot (f+1) (f+2),opCcx f (f+1) (f+2),
   opX (f+2),opCcx tag (f+2) (f+4),opX tag,
   opCcx tag (f+2) (f+3),opX tag,opX (f+2)]

def testPairOps (fuel : List ℕ) (a b R scr flag : ℕ) :=
  allZeroFlagOps (pairWires fuel a b R) scr flag

def flagsOps (D : FieldData) (fuel : List ℕ) (start scr f tag : ℕ) :=
  testPairOps fuel (wordAt D start 20) (wordAt D start 1) (wordSize D) scr f ++
  testPairOps fuel (wordAt D start 5) (wordAt D start 1) (wordSize D) scr (f+1) ++
  selectorOps tag f

end BranchOutputFlagsRL


namespace BranchOutputComputeRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

open BranchOutputRegistersRL BranchOutputFlagsRL

def inW (D : FieldData) := D.labW+1+2*wordSize D

def outW (D : FieldData) := inW D+3*D.labW+3*wordSize D

def cache (D : FieldData) := outW D

def flag (D : FieldData) := cache D+21*wordSize D

def scratch (D : FieldData) := flag D+5

def width (D : FieldData) := scratch D+scratchSize D

def aIn (D : FieldData) := D.labW+1

def bIn (D : FieldData) := D.labW+1+wordSize D

def sOut (D : FieldData) := inW D+2*D.labW

def thetaOut (D : FieldData) := sOut D+wordSize D

def n0Out (D : FieldData) := thetaOut D+D.labW

def n1Out (D : FieldData) := n0Out D+wordSize D

def computeOps (D : FieldData) (fuel : List ℕ) :=
  initOps D fuel (aIn D) (bIn D) (cache D) ++
  execPrefix D fuel (cache D) (scratch D) 16 ++
  flagsOps D fuel (cache D) (scratch D) (flag D) D.labW

end BranchOutputComputeRL


namespace BranchOutputCopyRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

open BranchOutputRegistersRL BranchOutputFlagsRL

open BranchOutputComputeRL

def copyOps (D : FieldData) (fuel : List ℕ) :=
  cnotCopyOps fuel 0 (inW D) D.labW ++
  cnotCopyOps fuel 0 (thetaOut D) D.labW ++
  muxCopyOps fuel (flag D+3) (wordAt D (cache D) 14) (wordAt D (cache D) 2) (sOut D) (wordSize D) ++
  muxCopyOps fuel (flag D+4) (wordAt D (cache D) 18) (wordAt D (cache D) 2) (n0Out D) (wordSize D) ++
  ctrlCopyOps fuel (flag D+4) (wordAt D (cache D) 19) (n1Out D) (wordSize D)

end BranchOutputCopyRL


namespace BranchOutputCircuitRL

open BaseFieldProgramCoreRL BranchOutputArithmeticRL

open BranchOutputRegistersRL BranchOutputFlagsRL

open BranchOutputComputeRL

open BranchOutputCopyRL

def ops (D : FieldData) (fuel : List ℕ) :=
  computeOps D fuel ++ copyOps D fuel ++ (computeOps D fuel).reverse

def circuit (D : FieldData) (N : ℕ) := compileOps (width D) (ops D (List.range N))

end BranchOutputCircuitRL


