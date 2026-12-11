-- Prove2me | Definitions.hex_b5.hex_1a.Def_DynApproxIdx_Main_NativeBindBridgedQueryLayout
-- name    : DynApproxIdx_Main_NativeBindBridgedQueryLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:52:20.083308+00:00
-- url     : https://prove2.me/theorems/b51ab77b-3ae2-5c92-a04d-f25b9929c218
-- title:
--   Bind separate sampler and measured query-side planes
-- statement:
--   The native binder prepares the low sampler side band and a distinct high band accepted by the measured builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_38.hex_b7.Def_DynApproxIdx_Main_FixedScaleQueryArena
import Definitions.hex_b8.hex_ae.Def_DynApproxIdx_Main_NativeRunAndPublishQueryLayer

namespace DynApproxIdx.Main.NativeBindBridgedQueryLayout
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (Pass wordsAt)
open NativeRunAndPublishQueryLayer (turn)
open SignatureArena (emitFields)
open FixedScaleQueryArena

def level := reg 20
def height := reg 21
def unit := reg 22
def names := reg 23
def depth := reg 24
def round := level/2
def inv := (104+2*height)*unit
def ceiling := inv+9*unit
def high (U H N j : ℕ) := 71*limit U H+j*N
def highExpr := 71*ceiling+level*names
def workExpr := 69*unit+level*names
def packetExpr := 69*unit+(height+1)*names
def persistent := 70*unit+2*unit*round
def temporary := inv+5*unit+2*level*names
def companionExpr : Pass → Expr | .runs => 2*ceiling | .pairs => 36*ceiling
def sourceExpr : Pass → Expr | .runs=>76*ceiling | .pairs=>78*ceiling
def ownEnd (mode : Pass) := sourceExpr mode+unit
def jobsExpr := 70*ceiling
def rowExpr := 72*ceiling+5*(level+1)
def widthExpr := 74*ceiling
def slots := [20,21,22,23,24]
def controls (mode : Pass) : List Expr  := [highExpr,companionExpr (turn mode),depth,jobsExpr]
def sampler : List Expr := [persistent,persistent+unit,temporary,temporary+names,packetExpr,workExpr]
def relay (mode : Pass) : List Expr := [rowExpr,ownEnd mode,widthExpr,sourceExpr (turn mode),ownEnd (turn mode)]
def program (mode : Pass) :=
  Cmd.seq (NativeErrataCallFrame.restore 24 slots) (.seq (emitFields 63 0 (controls mode))
    (.seq (emitFields 63 10 sampler) (.seq (emitFields 63 17 (relay mode))
      (.seq (.set 59 (ownEnd mode)) (.set 60 (reg 59))))))

def buffers (U H : ℕ) : Pass → ℕ | .runs=>sourceA U H | .pairs=>sourceB U H
def rawEnd (U H : ℕ) (mode : Pass) := buffers U H mode+U
def rowAt (U H j : ℕ) := directory U H+5*(j+1)
def writtenRegs : List ℕ := slots++[59,60]
def writes (f i : ℕ) := (f ≤ i ∧ i < f+4) ∨ (f+10 ≤ i ∧ i < f+16) ∨ (f+17 ≤ i ∧ i < f+22)

def Spec : Prop :=
  (∀ (R U H N j bound : ℕ) (mode : Pass) (s : NatState),
    256 ≤ U → 16*(H+1)*N ≤ U → j ≤ H → frame U H+32 < R → bound < R →
    s.mem 63=frame U H → wordsAt s.mem (frame U H+24) [j,H,U,N,bound] →
    let p:=planes U H N j (j/2)
    ∃ d,BEval R (program mode) s 22 d ∧
      wordsAt d.mem (frame U H) [high U H N j,companion U H (turn mode),bound,jobs U H] ∧
      wordsAt d.mem (frame U H+10) [p.persistentSide,p.persistentFlag,p.querySide,p.queryFlag,packets U N H,work U N j] ∧
      wordsAt d.mem (frame U H+17) [rowAt U H j,rawEnd U H mode,widthPlane U H,buffers U H (turn mode),rawEnd U H (turn mode)] ∧
      d.mem 59=rawEnd U H mode ∧ d.mem 60=rawEnd U H mode ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉writtenRegs → ¬writes (frame U H) i → d.mem i=s.mem i) ∧ (∀mode,(program mode).room) ∧
  ∀ (U H N j : ℕ),256 ≤ U → 16*(H+1)*N≤U → j ≤ H →
    jobs U H+limit U H ≤ high U H N j ∧ high U H N j+N≤directory U H ∧
    packets U N H+3*N ≤ high U H N j
end DynApproxIdx.Main.NativeBindBridgedQueryLayout


