-- Prove2me | Definitions.hex_d9.hex_6e.Def_DynApproxIdx_Main_FixedScaleOperationDispatch
-- name    : DynApproxIdx_Main_FixedScaleOperationDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:49:47.315008+00:00
-- url     : https://prove2.me/theorems/d96e0577-9b7d-56e6-9956-10d4a8b64396
-- title:
--   A shared native fixed-scale operation dispatcher
-- statement:
--   Every update or query starts at a single blocked read. The fixed prefix loads the real text length and error bound, decodes the position and optional letter for edits, connects the native pattern reader, and returns direct queries through a persistent operation-counter commit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
import Definitions.hex_d3.hex_3b.Def_DynApproxIdx_Main_DirectQueryFront

namespace DynApproxIdx.Main.FixedScaleDispatch
open RangeTree.RAM FixedScaleController DynBrooks
open RangeTree.RAM.Expr (reg)

def tag : DynApproxIdx.Main.Op→ℕ | .ins ..=>0 | .del ..=>1 | .qry κ _=>2+κ.code
def payload : DynApproxIdx.Main.Op→List ℕ | .ins i x=>[i,x] | .del i=>[i] | .qry _ P=>P.length::P

/-- The first instruction blocks for the next operation. Registers 4, 5 and 6
carry its tag, current text length and error threshold. An insertion also
supplies the position and letter in 45 and 46; a deletion supplies the position.
A query keeps all its length-prefixed pattern available for the native front. -/
def editInput := Cmd.seq (.read 45) (.seq (.ifLt (reg 4) 1 (.read 46) .skip) (.set 2 0))
def afterTag := Cmd.seq (.set 4 (reg 0)) (.seq (.set 5 (.load (.lit (header+3))))
  (.seq (.set 6 (.load (.lit header))) (.seq (.set 1 1) (.ifLt (reg 4) 2 editInput (.set 2 1)))))
def decode := Cmd.seq (.read 0) afterTag

def frontPc (e : ℕ) := e+decode.emit.size+2
def commitPc (e : ℕ) := frontPc e+34
def increment := Cmd.store (.lit (header+2)) (.load (.lit (header+2))+1)
def endPc (e : ℕ) := commitPc e+increment.emit.size+1

/-- The direct cases return through the shared commit, which records exactly
one finished operation. All other queries and both updates jump to the stated
handler entry points. A handler can also return through the shared commit. -/
def routine (e update hard : ℕ) : Program := decode.emit.code e ++ [.sub 7 2 1,.bltz 7 update] ++
  directQueryFront (frontPc e) hard ++ increment.emit.code (commitPc e) ++ [.jmp e]

def startPc (b p : ℕ) := (initProgram b p).emit.size
def machine (b p : ℕ) (u q : ℕ→Program) : Program :=
  let e:=startPc b p
  let update:=endPc e
  let hard:=update+(u update).length
  (initProgram b p).emit.code 0 ++ routine e update hard ++ u update ++ q hard

def Header {w : ℕ} (c : Config w) (k n j : ℕ) := (c.mem header).toNat=k ∧ (c.mem (header+3)).toNat=n ∧ (c.mem (header+2)).toNat=j

def DecodeResult (o : DynApproxIdx.Main.Op) (n k : ℕ) (s d : NatState) (tail : List ℕ) :=
  d.mem 4=tag o ∧ d.mem 5=n ∧ d.mem 6=k ∧ d.mem 1=1 ∧ d.output=s.output ∧ (∀i,128 ≤ i → d.mem i=s.mem i) ∧
  match o with
  | .ins i a=>d.mem 2=0 ∧ d.mem 45=i ∧ d.mem 46=a ∧ d.input=tail
  | .del i=>d.mem 2=0 ∧ d.mem 45=i ∧ d.input=tail
  | .qry _ P=>d.mem 2=1 ∧ d.input=P.length::(P++tail)

def Result {w} (e update hard : ℕ) (o : DynApproxIdx.Main.Op) (k j : ℕ) (T tail : List ℕ) (c d : Config w) : Prop :=
  (d.mem 4).toNat=tag o ∧ (d.mem 5).toNat=T.length ∧ (d.mem 6).toNat=k ∧
  match o with
  | .ins i a=>d.pc=update ∧ (d.mem 45).toNat=i ∧ (d.mem 46).toNat=a ∧ d.input=tail ∧ d.output=c.output ∧ ∀i,128 ≤ i → d.mem i=c.mem i
  | .del i=>d.pc=update ∧ (d.mem 45).toNat=i ∧ d.input=tail ∧ d.output=c.output ∧ ∀i,128 ≤ i → d.mem i=c.mem i
  | .qry κ P=>match directCount k T.length P.length κ with
    | none=>d.pc=hard ∧ (d.mem 0).toNat=P.length ∧ d.input=P++tail ∧ d.output=c.output ∧ ∀i,128 ≤ i → d.mem i=c.mem i
    | some count=>d.pc=e ∧ d.input=tail ∧ d.output=c.output++(List.range count).reverse ∧
      AnswerOK k P T (List.range count).reverse κ ∧ (d.mem (header+2)).toNat=j+1 ∧
      ∀i,128 ≤ i → i ≠ header+2 → d.mem i=c.mem i

def charge (k n : ℕ) : DynApproxIdx.Main.Op→ℕ
  | .ins .. | .del ..=>0
  | .qry κ P=>P.length+(directCount k n P.length κ).getD 0

def widthD := 8*(max decode.degree increment.degree+1)
def overhead := (decode.emit.size+2)*12+increment.emit.size+40

/-- Bounds for the finite arithmetic of one physical dispatch. The raw
pattern and letters may use a larger range than the text. -/
structure Domain (R w k n j : ℕ) (o : DynApproxIdx.Main.Op) : Prop where
  heap : 132 < cap R
  threshold : k < cap R
  text : n < cap R
  count : j+1 < cap R
  input : ∀v∈o.words,v < cap R
  width : widthD*Nat.clog 2 (R+3) ≤ w
  tags : 6 < 2^(w-1)
  sum : n+k+1 < 2^(w-1)
  pattern : ∀κ pat,o=DynApproxIdx.Main.Op.qry κ pat → pat.length < 2^(w-1)

end DynApproxIdx.Main.FixedScaleDispatch


