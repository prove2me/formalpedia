-- Prove2me | Definitions.hex_63.hex_9b.Def_SscPacketWriter
-- name    : SscPacketWriter
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:38.837848+00:00
-- url     : https://prove2.me/theorems/639be9f1-654b-524f-a1b0-c5eb7bdeb1f8
-- title:
--   Serialization of packet vertices
-- statement:
--   A uniform polynomial tape routine writes targets, selected affine rows and source exponents and forms in the input format of the vertex evaluator.

import Definitions.hex_53.hex_a4.Def_SscPacketModeMachine
import Definitions.hex_99.hex_6a.Def_SscPacketScalarMachine
import Definitions.hex_bf.hex_e2.Def_SscPacketPortMachine

namespace Ssc.D1.PacketWriter

open WordCode WordFunction ChildMembership
abbrev Env := Store 14
abbrev Readers (n : ℕ) := Inputs n 14

def low (u : Env) := u 0
def prec (u : Env) := (u 1).length
def levels (u : Env) := (u 2).length
def point (u : Env) := u 3
def layout (u : Env) := u 4
def half (u : Env) := (u 5).length
def dims (u : Env) := (u 6).length
def phase (u : Env) := (u 7).length
def shift (u : Env) := (u 8).length
def edges (u : Env) := (u 9).length
def group (u : Env) := (u 10).length
def key (u : Env) := (u 11).length
def span (u : Env) := (u 12).length
def exponents (u : Env) := u 13

def expand {n} (R : Readers n) : Readers (n+1) := ⟨fun s=>R.words (Fin.tail s),fun j=>lift (R.builds j)⟩
def field {n} (R : Readers n) (j : Fin 14) := size (R.builds j)
def natural {n} {f : Store n→ℕ} (F : Number f) : Routine (fun s=>TapeCodec.natural.write (f s)) := join F (literal [false])

def addr (col : Bool) (u : Env) (e : ℕ) := PacketPortMachine.port col (layout u) (dims u) (phase u) (group u) (edges u) (key u) e
def inGroup (col : Bool) (u : Env) (j : ℕ) := belongs col (layout u) (dims u) (phase u) (group u) j
def keepRow (u : Env) (j : ℕ) := inGroup false u j && decide (LayoutView.keyAt (layout u) j=key u)
def modes (outgoing : Bool) (u : Env) := PacketModeMachine.list outgoing (dims u) (phase u) (group u) (key u) (span u) (prec u)
def exponent (u : Env) (v : ℕ) := PacketModeMachine.expAt (exponents u) (key u) (span u) (prec u) v

def matrix (u : Env) (e j : ℕ) := PacketWeights.matrix (low u) (prec u) (levels u) (half u) (shift u) (point u) (layout u) e j
def crossing (u : Env) (e v : ℕ) := PacketWeights.crossing (low u) (prec u) (levels u) (half u) (dims u) (phase u) (shift u)
  (point u) (layout u) e (key u) (v/prec u) (v%prec u)
def moment (u : Env) (v j : ℕ) := PacketSource.value (low u) (prec u) (levels u) (layout u) (span u) (key u) (v/prec u) (v%prec u) j
def zero (u : Env) := PacketWeights.zeros (low u) (prec u) (levels u)

def pairAt (u : Env) (j : ℕ) (weight : List Bool) :=
  if inGroup true u j then TapeCodec.natural.write (addr true u j)++weight else TapeCodec.natural.write 0++zero u

def form (u : Env) (f : ℕ→List Bool) :=
  TapeCodec.natural.write (edges u)++(List.range (edges u)).flatMap (fun j=>pairAt u j (f j))

def row (u : Env) (e : ℕ) :=
  TapeCodec.natural.write (addr false u e)++(form u (matrix u e)++(modes false u).flatMap (crossing u e))

def source (u : Env) (v : ℕ) := TapeCodec.natural.write (exponent u v)++form u (moment u v)

def contents (u : Env) :=
  let rows := WordSelection.indices (edges u) (keepRow u)
  let ins := modes false u
  let outs := modes true u
  [true]++(TapeCodec.natural.write (prec u)++(TapeCodec.natural.write ins.length++
    (ins.flatMap (fun v=>TapeCodec.natural.write (exponent u v))++
    ((TapeCodec.natural.write rows.length++rows.flatMap (row u))++(TapeCodec.natural.write outs.length++outs.flatMap (source u))))))

variable {n : ℕ} (R : Readers n) {j v e : Store n→ℕ} {f : Store n→List Bool}

noncomputable def portWord (col : Bool) (J : Number j) : Number (fun s=>addr col (R.words s) (j s)) :=
  PacketPortMachine.rankWord col (R.builds 4) (field R 6) (field R 7) (field R 10) (field R 9) (field R 11) J

def groupWord (col : Bool) (J : Number j) : Truth (fun s=>inGroup col (R.words s) (j s)) :=
  matchWire col (R.builds 4) (field R 6) (field R 7) (field R 10) J

def rowTest (J : Number j) : Truth (fun s=>keepRow (R.words s) (j s)) :=
  (whenTrue (groupWord R false J) (eqTest (LayoutView.key (R.builds 4) J) (field R 11)) (literal [false])).convert (fun s=>by
    cases h : inGroup false (R.words s) (j s) <;> simp [keepRow,h,layout,key] <;> rfl)

def expWord (V : Number v) : Number (fun s=>exponent (R.words s) (v s)) :=
  PacketModeMachine.exponent (R.builds 13) (field R 11) (field R 12) (field R 1) V

noncomputable def numModes (o : Bool) : Number (fun s=>(modes o (R.words s)).length) :=
  PacketModeMachine.total o (field R 6) (field R 7) (field R 10) (field R 11) (field R 12) (field R 1)

noncomputable def eachMode {f : Store (n+1)→List Bool} (o : Bool) (F : Routine f) :
    Routine (fun s=>(modes o (R.words s)).flatMap (fun v=>f (Fin.cons (natWord v) s))) :=
  PacketModeMachine.emit o (field R 6) (field R 7) (field R 10) (field R 11) (field R 12) (field R 1) F

noncomputable def matrixWord (sound : BinaryMagnitude.Sound) (E : Number e) (J : Number j) :
    Routine (fun s=>matrix (R.words s) (e s) (j s)) :=
  PacketWeights.matrixEntry sound (R.builds 0) (field R 1) (field R 2) (field R 5) (field R 8) (R.builds 3) (R.builds 4) E J

noncomputable def crossingWord (sound : BinaryMagnitude.Sound) (E : Number e) (V : Number v) :
    Routine (fun s=>crossing (R.words s) (e s) (v s)) :=
  PacketWeights.crossingEntry sound (R.builds 0) (field R 1) (field R 2) (field R 5) (field R 6) (field R 7) (field R 8)
    (R.builds 3) (R.builds 4) E (field R 11) (quotient V (field R 1)) (remainder V (field R 1))

noncomputable def momentWord (sound : BinaryMagnitude.Sound) (V : Number v) (J : Number j) :
    Routine (fun s=>moment (R.words s) (v s) (j s)) :=
  PacketSource.routine sound (R.builds 0) (field R 1) (field R 2) (R.builds 4) (field R 12) (field R 11)
    (quotient V (field R 1)) (remainder V (field R 1)) J

noncomputable def pairWord (J : Number j) (F : Routine f) : Routine (fun s=>pairAt (R.words s) (j s) (f s)) :=
  whenTrue (groupWord R true J) (join (natural (portWord R true J)) F)
    (join (literal (TapeCodec.natural.write 0)) (PacketWeights.zeroWord (R.builds 0) (field R 1) (field R 2)))

noncomputable def formWord {f : Store (n+1)→List Bool} (F : Routine f) :
    Routine (fun s=>form (R.words s) (fun j=>f (Fin.cons (natWord j) s))) :=
  let e := field R 9
  let pairs := pairWord (expand R) (size (argument 0)) F
  (join (natural e) (tabulate pairs e)).convert (fun s=>by simp only [expand,Fin.tail_cons,Fin.cons_zero,lengthNat,form,edges])

noncomputable def rowWord (sound : BinaryMagnitude.Sound) (E : Number e) : Routine (fun s=>row (R.words s) (e s)) := by
  let pos := size (argument (0:Fin (n+1)))
  let columns := formWord R (matrixWord (expand R) sound (lift E) pos)
  let incoming := eachMode R false (crossingWord (expand R) sound (lift E) pos)
  apply (join (natural (portWord R false E)) (join columns incoming)).convert
  intro s; simp only [expand,Fin.tail_cons,Fin.cons_zero,lengthNat,row]

noncomputable def sourceWord (sound : BinaryMagnitude.Sound) (V : Number v) : Routine (fun s=>source (R.words s) (v s)) := by
  let columns := formWord R (momentWord (expand R) sound (lift V) (size (argument 0)))
  apply (join (natural (expWord R V)) columns).convert
  intro s; simp only [expand,Fin.tail_cons,Fin.cons_zero,lengthNat,source]

noncomputable def build (sound : BinaryMagnitude.Sound) : Routine (fun s=>contents (R.words s)) := by
  let pos := size (argument (0:Fin (n+1)))
  let sub := expand R
  let target := eachMode R false (natural (expWord sub pos))
  let chosen := rowTest sub pos
  let num := WordSelection.count chosen (field R 9)
  let rows := tabulate (whenTrue chosen (rowWord sub sound pos) (literal [])) (field R 9)
  let left := join (natural num) rows
  let right := join (natural (numModes R true)) (eachMode R true (sourceWord sub sound pos))
  let body := join target (join left right)
  apply (join (literal [true]) (join (natural (field R 1)) (join (natural (numModes R false)) body))).convert
  intro s; simp only [sub,expand,Fin.tail_cons,Fin.cons_zero,lengthNat,contents,WordSelection.indices,WordSelection.kept,prec,edges]

end Ssc.D1.PacketWriter


