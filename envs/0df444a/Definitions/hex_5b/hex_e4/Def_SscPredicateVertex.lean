-- Prove2me | Definitions.hex_5b.hex_e4.Def_SscPredicateVertex
-- name    : SscPredicateVertex
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:25:27.985589+00:00
-- url     : https://prove2.me/theorems/5be499b0-4d1a-53da-8c5a-f27c17b10864
-- title:
--   Uniform machines for local predicates
-- statement:
--   Parse the actual vertex query, apply the supplied word predicate and write its coefficient record.

import Definitions.hex_bb.hex_bb.Def_SscVertexResources
import Definitions.hex_8c.hex_e7.Def_SscVertexValue
import Definitions.hex_4f.hex_a7.Def_SscQueryLayout
import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord
import Definitions.hex_68.hex_e7.Def_SscBinaryCompare

namespace Ssc.PredicateVertex

open D1 WordCode WordFunction WordProcedure WordRecords Resources VertexProgram

def parse : Block 20 := Block.seq header (Block.seq rowIndex (Block.seq readArgs selectedRow))

theorem parses : Poly parse := poly_seq VertexResources.headerPoly (poly_seq VertexResources.indexPoly (poly_seq VertexResources.argsPoly VertexResources.selectPoly))

def snapshot (s : Store 20) : Store 20 := parse.proc.result s

def reg (j : Fin 20) : Operation 20 20 where
  input := Function.Embedding.refl _
  output := j
  body := parse
  eval s := snapshot s j
  polynomial := parses
  correct s := congrArg (fun t=>parse.proc.result t j) (show s=s ∘ (Function.Embedding.refl (Fin 20)) from rfl)

def source (raw : List Bool) : Store 20 := Fin.cons raw (fun _=>[])
def field (raw : List Bool) (j : Fin 20) := snapshot (source raw) j
attribute [local irreducible] snapshot parse
def takeField {b : ℕ} {f : Store b→List Bool} (X : Routine f) (j : Fin 20) : Routine (fun s=>field (f s) j) :=
  let inputs : ∀k : Fin 20,Routine (fun s=>source (f s) k) := Fin.cases X (fun _=>literal [])
  let op : Routine (fun v : Store 20=>snapshot v j) :=
    ⟨20,reg j,fun _=>rfl⟩
  compose (f:=fun v : Store 20=>snapshot v j) (g:=fun k s=>source (f s) k) op inputs

def desc (I : D1.Input) (v : Vertex I) := Sum.elim I.leftDescription I.rightDescription v

theorem fields (I : D1.Input) (v : Vertex I) (args : List Bool) :
    let raw := (query I v args).flatMap symbolBits
    field raw description=desc I v ∧ field raw wires=args ∧ field raw prec=natWord I.prec := by
  intro raw
  let s := source raw
  let a := header.proc.result s
  let t := rowIndex.proc.result a
  let u := readArgs.proc.result t
  have hd : VertexProof.HeaderReady I v args a := VertexProof.headerCorrect I v args s (by
    change (query I v args).flatMap symbolBits=VertexProof.stream (query I v args) []; simp [VertexProof.stream])
  obtain ⟨ti,tx⟩ := VertexProof.readIndex I v args a hd
  have us : u savedRows=VertexProof.stream ((VertexProof.rows I).flatMap VertexProof.rowWord) (VertexProof.stream (VertexProof.trailer I v args) []) :=
    (readArgs.frame savedRows (by decide) t).trans ((rowIndex.frame savedRows (by decide) a).trans hd.saved)
  have ux : u index_=List.replicate (VertexProof.address v) true := (readArgs.frame index_ (by decide) t).trans tx
  have up : u prec=natWord I.prec := (readArgs.frame prec (by decide) t).trans ((rowIndex.frame prec (by decide) a).trans hd.precision)
  have ws := (VertexProof.argsCorrect t args ti).1
  have unpacked (j : Fin 20) : field raw j=selectedRow.proc.result u j := by
    simp only [field,snapshot,parse,Block.seq,Proc.seq_result,u,t,a,s]
  rw [unpacked,unpacked,unpacked]
  have expr : (VertexProof.rowAt I v).description=desc I v := by cases v <;> rfl
  exact ⟨(VertexProof.selectDescription I v _ u us ux).trans expr,(selectedRow.frame wires (by decide) u).trans ws,
    (selectedRow.frame prec (by decide) u).trans up⟩

abbrev Predicate := List Bool→List Bool→Bool
abbrev Gate (b : Predicate) := Truth (fun s : Store 2=>b (s 0) (s 1))
def value (b : Predicate) (raw : List Bool) :=
  WordChunk.padded (field raw prec).length [b (field raw description) (field raw wires)]
noncomputable def entry (b : Predicate) (I : D1.Input) (v : Vertex I) (args : List Bool) : Polynomial (D1.Coeff I) :=
  Polynomial.C ((bitsValue [b (desc I v) args] : ℕ) : D1.Coeff I)

def evaluation (b : Predicate) (G : Gate b) {n : ℕ} {f : Store n→List Bool} (R : Routine f) : Routine (fun s=>value b (f s)) :=
  BinaryMagnitude.pad (two G (takeField R description) (takeField R wires)) (size (takeField R prec))

def finalState (b : Predicate) (s : TapeTask.State) := TapeTask.threeWords (value b (s 0)) [] []
def columns (b : Predicate) (G : Gate b) : ∀i,Routine (fun s=>finalState b s i) :=
  TapeTask.arguments (evaluation b G (argument 0)) (literal []) (literal [])

theorem constantRecord (I : D1.Input) (a : D1.Coeff I) (one : I.ell=1) :
    record I (Polynomial.C a)=(TapeCodec.residue I.prec).write a := by
  cases I with
  | mk scale p k l r e lp rp ld rd =>
    change k=1 at one
    subst k
    change (List.finRange 1).flatMap (fun j=>(List.finRange p).map (fun i=>((Polynomial.C a).coeff j.val).val.testBit i.val))=_
    rw [show List.finRange 1=[0] by rfl]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Fin.val_zero,Polynomial.coeff_C_zero]
    rfl

theorem output (b : Predicate) (I : D1.Input) (v : Vertex I) (x : List Bool) (ell : I.ell=1) :
    value b ((query I v x).flatMap symbolBits)=record I (entry b I v x) := by
  obtain ⟨d,a,p⟩ := fields I v x
  rw [value,d,a,p,lengthNat,BinaryMagnitude.padEncoding]
  exact (constantRecord I _ ell).symm

end Ssc.PredicateVertex


