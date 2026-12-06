-- Prove2me | Definitions.hex_09.hex_7c.Def_SscColorMachine
-- name    : SscColorMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:00.530335+00:00
-- url     : https://prove2.me/theorems/097c0247-3fdc-5c76-ad0c-3c4087b11228
-- title:
--   Tape interface for the complete packing coloring
-- statement:
--   Decodes a network's endpoint table, colors all vertices of both sides, and emits the two ordered label lists.

import Definitions.hex_4e.hex_ee.Def_SscGreedyTapeRun
import Definitions.hex_58.hex_33.Def_SscColorSweep
import Definitions.hex_17.hex_0d.Def_SscBinaryInput

namespace Ssc.D1.ColorMachine

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingChoice ColorSweep

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

private theorem triple (a : Store 3) : a= ![a 0,a 1,a 2] := by funext j; fin_cases j <;> rfl

def named {w} (p : Operation w 3) : Operation w 3 where
  input := p.input
  output := p.output
  body := p.body
  eval s := p.eval ![s 0,s 1,s 2]
  polynomial := p.polynomial
  correct s := (p.correct s).trans (congrArg p.eval (triple _))

attribute [local irreducible] GreedyTape.both
def colorCode : Command 8 94 := sequence [
  bitAt 3 false,call (named GreedyTape.both) 4 ![0,1,3],call (PackingScore.inputHead (by decide)) 0 ![4],
  call (PackingScore.inputRest (by decide)) 5 ![4],bitAt 3 true,call (named GreedyTape.both) 6 ![0,2,3],
  call (PackingScore.inputRest (by decide)) 7 ![6],call (packOp.place (Fin.castAddEmb 86)) 5 ![5],appendTo 5 7]

def colors := exportWord (n:=3) (t:=5) colorCode 5

theorem tables {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (lc rc : List Bool) (left : lc.length=l) (right : rc.length=r) :
    let coloring := greedyColoring ends k hk
    colors.eval ![graph ends (ColorSweep.initial l r k),lc,rc]=framed (words coloring.1) (words coloring.2) := by
  let m := ColorSweep.initial l r k
  let first := GreedyWords.sweep hk ends ((List.finRange l).map Sum.inl) m
  let last := GreedyWords.sweep hk ends ((List.finRange r).map Sum.inr) first.1
  let a := first.2.flatMap GreedyWords.label
  let b := last.2.flatMap GreedyWords.label
  have L : GreedyTape.both.eval ![graph ends m,lc,[false]]=framed (graph ends first.1) a :=
    GreedyTape.bothValue hk ends m Sum.inl false (fun _=>rfl) lc left
  have R : GreedyTape.both.eval ![graph ends first.1,rc,[true]]=framed (graph ends last.1) b :=
    GreedyTape.bothValue hk ends first.1 Sum.inr true (fun _=>rfl) rc right
  let s := WordProcedure.initial 5 (![graph ends m,lc,rc] : Store 3)
  have x : s 0=graph ends m := rfl
  have l_ : s 1=lc := rfl
  have r_ : s 2=rc := rfl
  have out : colorCode.eval s 5=framed a b := by
    have firstWords := WordRecords.split (graph ends first.1) a
    have lastWords := WordRecords.split (graph ends last.1) b
    simp (disch := decide) [colorCode,named,Operation.place,PackingScore.inputHead,PackingScore.inputRest,headOp,restOp,
      packOp,operation,Function.update_of_ne,x,l_,r_,L,firstWords.1,firstWords.2,R,lastWords.2] <;> simp [framed,List.append_assoc]
  have exact_ := ColorSweep.both hk ends
  exact out.trans (congrArg₂ framed exact_.1 exact_.2)

def request (l r : ℕ) (x : List Bool) := framed (List.replicate l true) (framed (List.replicate r true) x)
def response {l r k : ℕ} (c : Coloring l r k) := framed (words c.1) (words c.2)

def external : Command 4 102 := sequence [
  call ((unaryOp BinaryInput.decode).place (Fin.castAddEmb 87)) 0 ![0],
  call (PackingScore.inputHead (by decide)) 1 ![0],call (PackingScore.inputRest (by decide)) 0 ![0],
  call (PackingScore.inputHead (by decide)) 2 ![0],call (PackingScore.inputRest (by decide)) 0 ![0],
  call (named colors) 0 ![0,1,2]]

theorem result {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (s : Store 106)
    (input : s 0=BinaryInput.pairs (request l r (graph ends (ColorSweep.initial l r k)))) :
    external.code.proc.result s 0=response (greedyColoring ends k hk) := by
  let a := s ∘ visible 4 102
  have raw : a 0=BinaryInput.pairs (request l r (graph ends (ColorSweep.initial l r k))) := input
  have run := congrFun (external.result s) 0
  change external.code.proc.result s 0=external.eval a 0 at run
  rw [run]
  have out := tables hk ends (List.replicate l true) (List.replicate r true) List.length_replicate List.length_replicate
  simp (disch := decide) [external,unaryOp,named,Operation.place,PackingScore.inputHead,PackingScore.inputRest,headOp,restOp,
    operation,Function.update_of_ne,raw,BinaryInput.decoded,request,WordRecords.split,out,response]

end Ssc.D1.ColorMachine


