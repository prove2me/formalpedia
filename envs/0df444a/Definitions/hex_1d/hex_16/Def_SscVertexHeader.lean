-- Prove2me | Definitions.hex_1d.hex_16.Def_SscVertexHeader
-- name    : SscVertexHeader
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:00.169617+00:00
-- url     : https://prove2.me/theorems/1d16d1b3-8df8-530e-b0bf-5ba8c923fcc6
-- title:
--   Reading network dimensions and tables
-- statement:
--   The fixed header program stores the precision, saves the tables and reaches the addressed query.

import Definitions.hex_7f.hex_0b.Def_SscVertexRowProgram

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.WordCode.Block Ssc.D1.VertexProgram

abbrev FieldPort := { i : Reg // input≠i ∧ i≠unaryFlag }
abbrev Fields := List (FieldPort × ℕ)

def readFields (fs : Fields) : Code := series (fs.map (fun f =>
  readN input f.1.val f.1.property.1 (by decide) f.1.property.2))

def numbersOf (fs : Fields) := fs.flatMap (fun entry => Ssc.unary entry.2)

def assigned : Fields → Store 20 → Store 20
  | [],s => s
  | (p,n)::fs,s => assigned fs (Function.update s p.val (List.replicate n true))

theorem sameAssigned (fs : Fields) (a b : Store 20) (j : Reg) (h : a j=b j) :
    assigned fs a j=assigned fs b j := by
  induction fs generalizing a b with
  | nil => exact h
  | cons x fs ih =>
    obtain ⟨p,n⟩ := x
    apply ih
    by_cases e : j=p.val <;> simp [e,h]

theorem fieldsCorrect (fs : Fields) (s : Store 20) (rest : List Bool) (w : s input=stream (numbersOf fs) rest) :
    let t := (readFields fs).proc.result s
    t input=rest ∧ ∀ j, j≠input → j≠unaryFlag → t j=assigned fs s j := by
  induction fs generalizing s with
  | nil => exact ⟨w,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨p,n⟩ := x
    let slots : UnaryReader.Slots 20 := ⟨input,p.val,unaryFlag,p.property.1,by decide,p.property.2⟩
    let a := (readN input p.val p.property.1 (by decide) p.property.2).proc.result s
    have hs : s input=stream (Ssc.unary n) (stream (numbersOf xs) rest) := by
      simpa only [numbersOf,List.flatMap_cons,stream_append] using w
    obtain ⟨eq,_⟩ := UnaryReader.read slots s n (stream (numbersOf xs) rest) hs
    change a=_ at eq
    have ai : a input=stream (numbersOf xs) rest := by rw [eq]; apply UnaryReader.fsrc
    obtain ⟨next,hr⟩ := ih a ai
    refine ⟨next,?_⟩
    intro j hj hflag
    change (readFields xs).proc.result a j=assigned xs (Function.update s p.val (List.replicate n true)) j
    rw [hr j hj hflag]
    apply sameAssigned
    rw [eq]
    by_cases h : j=p.val <;> simp [UnaryReader.frame,slots,h,hj,hflag,p.property.1.symm,p.property.2]

def dimensions (I : Input) : Fields := [
  (⟨junk,by decide⟩,I.s),(⟨prec,by decide⟩,I.prec),(⟨junk,by decide⟩,I.ell),
  (⟨leftCount,by decide⟩,I.left),(⟨rightCount,by decide⟩,I.right),(⟨junk,by decide⟩,I.edges)]

abbrev rowWord {e : ℕ} (r : Reader.Row e) := encodeTensorVertex r.ports r.description
def leftRows (I : Input) : List (Reader.Row I.edges) :=
  List.ofFn (fun i : Fin I.left => ⟨I.leftPort i,I.leftDescription i⟩)
def rightRows (I : Input) : List (Reader.Row I.edges) :=
  List.ofFn (fun i : Fin I.right => ⟨I.rightPort i,I.rightDescription i⟩)
def rows (I : Input) := leftRows I++rightRows I
def side {I : Input} : Vertex I → Bool := Sum.elim (fun _=>false) (fun _=>true)
def num {I : Input} : Vertex I → ℕ := Sum.elim Fin.val Fin.val
def address {I : Input} : Vertex I → ℕ := Sum.elim Fin.val (fun i=>I.left+i.val)
def trailer (I : Input) (v : Vertex I) (args : List Bool) := bit (side v)::(Ssc.unary (num v)++args.map bit)
def rowAt (I : Input) : Vertex I → Reader.Row I.edges :=
  Sum.elim (fun i=>⟨I.leftPort i,I.leftDescription i⟩) (fun i=>⟨I.rightPort i,I.rightDescription i⟩)

theorem rows_length (I : Input) : (rows I).length=I.left+I.right := by simp [rows,leftRows,rightRows]

theorem unpack (I : Input) (v : Vertex I) (args : List Bool) :
    query I v args=numbersOf (dimensions I) ++ (rows I).flatMap rowWord ++ trailer I v args := by
  have ofMap {n : ℕ} {α : Type} (f : Fin n→α) : List.ofFn f=(List.finRange n).map f := List.ofFn_eq_map
  cases v <;> simp [query,encode,encodePortNetwork,rows,leftRows,rightRows,ofMap,List.flatMap_map,Function.comp_def,rowWord,
    numbersOf,dimensions,trailer,side,num,bit,List.append_assoc]

structure HeaderReady (I : Input) (v : Vertex I) (args : List Bool) (s : Store 20) : Prop where
  input_ : s input=stream (trailer I v args) []
  saved : s savedRows=stream ((rows I).flatMap rowWord) (stream (trailer I v args) [])
  left : s leftCount=List.replicate I.left true
  precision : s prec=List.replicate I.prec true

set_option maxHeartbeats 1500000 in
theorem headerCorrect (I : Input) (v : Vertex I) (args : List Bool) (s : Store 20)
    (hs : s input=stream (query I v args) []) : HeaderReady I v args (header.proc.result s) := by
  let rest := stream (trailer I v args) []
  let table := stream ((rows I).flatMap rowWord) rest
  let a := headerFields.proc.result s
  have h0 : s input=stream (numbersOf (dimensions I)) table := by rw [hs,unpack,stream_append,stream_append]
  obtain ⟨ai,hf⟩ := fieldsCorrect (dimensions I) s table h0
  have shape : readFields (dimensions I)=headerFields := rfl
  rw [shape] at ai hf
  change a input=table at ai
  have al : a leftCount=List.replicate I.left true := by
    rw [show a leftCount=assigned (dimensions I) s leftCount from hf leftCount (by decide) (by decide)]
    simp (disch := decide) [dimensions,assigned]
  have ar : a rightCount=List.replicate I.right true := by
    rw [show a rightCount=assigned (dimensions I) s rightCount from hf rightCount (by decide) (by decide)]
    simp (disch := decide) [dimensions,assigned]
  have ap : a prec=List.replicate I.prec true := by
    rw [show a prec=assigned (dimensions I) s prec from hf prec (by decide) (by decide)]
    simp (disch := decide) [dimensions,assigned]
  let setup := saveTables
  let b := setup.proc.result a
  have bi : b input=table := (setup.frame input (by decide) a).trans ai
  have bc : b allRows=List.replicate (rows I).length true := by
    simp (disch := decide) [b,setup,saveTables,series,Block.seq,Block.skip,Block.assign,Block.append,rows_length,al,ar]
  have data : b savedRows=table := by
    simp (disch := decide) [b,setup,saveTables,series,Block.seq,Block.skip,Block.assign,Block.append,ai]
  let skipAll := skipTables
  let t := skipAll.proc.result b
  have consumed : t input=rest := manyReads allRows skipRow (by decide) (by decide) rowWord
    (fun row => skipVertex row.ports row.description) (rows I) b rest bc bi
  change HeaderReady I v args t
  exact ⟨consumed,(skipAll.frame savedRows (by decide) b).trans data,
    (skipAll.frame leftCount (by decide) b).trans ((setup.frame leftCount (by decide) a).trans al),
    (skipAll.frame prec (by decide) b).trans ((setup.frame prec (by decide) a).trans ap)⟩

end Ssc.D1.VertexProof


