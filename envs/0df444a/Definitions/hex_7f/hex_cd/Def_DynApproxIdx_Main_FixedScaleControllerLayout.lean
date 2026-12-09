-- Prove2me | Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout
-- name    : DynApproxIdx_Main_FixedScaleControllerLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:37:22.548961+00:00
-- url     : https://prove2.me/theorems/7fcd3bb8-1160-5a42-b9e3-9e692c273ba7
-- title:
--   Shared directory and native initialization for the fixed-scale dynamic index
-- statement:
--   The native program reads the error threshold and scale, computes the number of shared compression rounds and allocates an empty root descriptor for every bottom-up run and half-compression pass. The persistent source, companion, per-round name and rectangle arenas have explicit addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
import Definitions.hex_c6.hex_56.Def_DynApproxIdx_Main_FixedParseFamily
namespace DynApproxIdx.Main.FixedScaleController
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- This header starts above the compiled command's temporary words. Each
pass row holds one physical input root, its population, the next transition,
its per-name side plane, and the base of its measured companion records. -/
def header := 128
def directory := 160
structure PassRow where
  source : ℕ
  population : ℕ
  half : Bool
  side : ℕ
  companion : ℕ
def PassRow.words (r : PassRow) := [r.source,r.population,if r.half then 1 else 0,r.side,r.companion]
def rowAddress (D j : ℕ) := D+5*j
def rowAt (m : ℕ→ℕ) (D j : ℕ) (r : PassRow) := ∀i : Fin 5,m (rowAddress D j+i)=(r.words)[i.val]!

/-- The nonterminal directory is bottom-up. Rounds always consist of a
run pass followed by one half-compression pass shared by all versions. -/
def rounds (b s : ℕ) := 3*((b+16)*Nat.clog 2 s)
def levels (b s : ℕ) := 2*rounds b s
def arenaSize (b power s : ℕ) := (256+60*(b+16)*s)*(s+3)^power
def firstSource (b s : ℕ) := directory+5*levels b s+32
def runCompanion (U : ℕ) := U
def halfCompanion (U : ℕ) := 34*U
def jobBuffer (U : ℕ) := 67*U
def sidePlane (U round : ℕ) := 70*U+2*U*round
def rectangleBase (U H : ℕ) := (72+2*H)*U

def emptyRun (U : ℕ) : PassRow := ⟨0,0,false,0,runCompanion U⟩
def emptyHalf (U round : ℕ) : PassRow := ⟨0,0,true,sidePlane U round,halfCompanion U⟩

/-- Header fields in order: k, scale, completed operation count, current
text length, row directory, pass count, terminal ID plus one, arena size,
source allocation cursor, dictionary root, comparison radix, active dyadic
directory, and fallback flag. -/
def headerWords (b power k s : ℕ) :=
  let U:=arenaSize b power s
  [k,s,0,0,directory,levels b s,0,U,firstSource b s,0,U,0,0]
def headerAt (m : ℕ→ℕ) (b power k s : ℕ) := ∀i : Fin 13,m (header+i)=(headerWords b power k s)[i.val]!

def dirPtr (D j : Expr) := D+5*j

/-- D in register 61, pass ordinal in 62. The active source root, count,
mode, side plane, and companion base are returned in 44--48. -/
def selectRow := Cmd.seq (.set 63 (dirPtr (reg 61) (reg 62))) (.seq (.set 44 (.load (reg 63)))
  (.seq (.set 45 (.load (reg 63+1))) (.seq (.set 46 (.load (reg 63+2)))
  (.seq (.set 47 (.load (reg 63+3))) (.set 48 (.load (reg 63+4)))))))

/-- Publish root 54 and population 55 only after the row splice completes. -/
def commitRow := Cmd.seq (.set 63 (dirPtr (reg 61) (reg 62))) (.seq (.store (reg 63) (reg 54)) (.store (reg 63+1) (reg 55)))

inductive Source where
  | constant (v : ℕ)
  | register (r : ℕ)
def Source.expr : Source→Expr | .constant x=>.lit x | .register i=>reg i
def Source.value (m : ℕ→ℕ) : Source→ℕ | .constant x=>x | .register i=>m i
def fields (r j : ℕ) : List Source→Cmd
  | []=>.skip
  | x::xs=>.seq (.store (reg r+Expr.lit j) x.expr) (fields r (j+1) xs)
def initHeader : List Source := [.register 0,.register 1,.constant 0,.constant 0,.constant directory,.register 5,.constant 0,
  .register 6,.register 8,.constant 0,.register 6,.constant 0,.constant 0]
def initPair : List Source := [.constant 0,.constant 0,.constant 0,.constant 0,.register 6,
  .constant 0,.constant 0,.constant 1,.register 12,.register 14]
def setAll : List (ℕ×Expr)→Cmd
  | []=>.skip
  | (r,e)::rest=>.seq (.set r e) (setAll rest)
def setAllState : List (ℕ×Expr)→NatState→NatState
  | [],s=>s
  | (r,e)::rest,s=>setAllState rest (s.put r (e.eval s.mem))
def repeatScale : ℕ→Cmd
  | 0=>.skip
  | n+1=>.seq (.set 6 (reg 6*reg 7)) (repeatScale n)
def doubleStep := setAll [(2,reg 2*2),(3,reg 3+1)]
def logLoop := Cmd.whileLt (reg 2) (reg 1) doubleStep
def arithmetic (b : ℕ) := [(4,Expr.lit (3*(b+16))*reg 3),(5,2*reg 4),(6,256+Expr.lit (60*(b+16))*reg 1),(7,reg 1+3)]
def firstRegs := [(8,192+5*reg 5),(9,Expr.lit header),(10,Expr.lit directory),(11,Expr.lit 0),
  (12,70*reg 6),(13,2*reg 6),(14,34*reg 6)]
def advance := setAll [(10,reg 10+10),(12,reg 12+reg 13),(11,reg 11+1)]
def pairBody := Cmd.seq (fields 10 0 initPair) advance
def rowLoop := Cmd.whileLt (reg 11) (reg 4) pairBody
def initProgram (b power : ℕ) := Cmd.seq (.read 0) (.seq (.read 1) (.seq (setAll [(2,1),(3,0)]) (.seq logLoop
  (.seq (setAll (arithmetic b)) (.seq (repeatScale power) (.seq (setAll firstRegs) (.seq (fields 9 0 initHeader) rowLoop)))))))

/-- The sealed data and all untouched words can be consumed before the next
operation starts. The operation reads the two fixed-scale initialization words. -/
def Initialized (b power k s : ℕ) (before after : NatState) :=
  after.input=before.input.drop 2 ∧ after.output=before.output ∧ headerAt after.mem b power k s ∧
  (∀j,j<rounds b s → rowAt after.mem directory (2*j) (emptyRun (arenaSize b power s)) ∧
     rowAt after.mem directory (2*j+1) (emptyHalf (arenaSize b power s) j)) ∧
  ∀i,Outside 64 i → 15 ≤ i → (i<header ∨ header+13 ≤ i) → (i<directory ∨ directory+5*levels b s ≤ i) → after.mem i=before.mem i

def assemble (b power : ℕ) (body : DynBrooks.Program) : DynBrooks.Program := (initProgram b power).emit.code 0 ++ (.read 0)::body

def observe {w} (c : DynBrooks.Config w) : NatState := ⟨fun i=>(c.mem i).toNat,c.input,c.output⟩

def initTicks (b power s : ℕ) := 4*Nat.clog 2 s+14*rounds b s+power+32

end DynApproxIdx.Main.FixedScaleController


