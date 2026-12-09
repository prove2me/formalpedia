-- Prove2me | Definitions.hex_ff.hex_38.Def_DynApproxIdx_Main_NativeCompiledParseEdit
-- name    : DynApproxIdx_Main_NativeCompiledParseEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:27:27.12695+00:00
-- url     : https://prove2.me/theorems/ff38ee02-bdab-5e90-a494-13d14759b72e
-- title:
--   Physical insertion of an emitted compression patch into a persistent parse row
-- statement:
--   A short array of named six-word compression descriptors and the next pass side-bit plane supply the replacement for one retained parse row. The same program constructs the replacement and uses the original beginning of its allocations to repair the final measured splice.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree
import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice
namespace DynApproxIdx.Main.NativeCompiledParseEdit
open MeasuredSequence OrderedNameTable NativeReplacementTree NativeMeasuredSplice NativeNumericFormation
open NativeCompanionReplay SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def restore : List (ℕ×ℕ) := [(51,50),(50,44),(52,45),(53,47),(57,48),(58,49)]
def program (mode : Pass) := Cmd.seq (.set 60 (reg 6)) (.seq NativeReplacementTree.program
  (.seq (moveAll restore) (NativeMeasuredSplice.program mode)))

def allocated (x : Table) (i n : ℕ) (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) :=
  wordsPerRow rs.length*rs.length+spliceWords x (build width side rs) i n

def duration (modeArena : Arena) (x : Table) (i n : ℕ) (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) :=
  ticksPerRow rs.length*rs.length+9+
    NativeMeasuredSplice.time modeArena x (build width side rs) i n (wordsPerRow rs.length*rs.length)

def changed (a : Arena) (lo hi j : ℕ) := touched a lo hi j ∨ j∈NativeReplacementTree.regs ∨ j∈({50,51,52,53,57,58,60} : Finset ℕ)

/-- Call arguments share one 13-word source/name arena. Registers 44,45,47
hold the original root, splice rank, and removal count while the short
replacement is built. Registers 48,49,59 retain the permanent layout. -/
structure Input (mode : Pass) (a : Arena) (top q bitBase : ℕ) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) (s : NatState) : Prop where
  arena : Enough a
  start : 128 ≤ top
  capacity : top+allocated x i n width side rs ≤ a.limit
  bufferBeyond : a.limit ≤ q
  sideBeyond : a.limit ≤ bitBase
  bufFit : q+6*rs.length<a.R
  bitFit : bitBase<a.R
  rowsFit : rs.length+2<a.R
  count : optCount x+rs.length<a.R
  cut : i<a.R
  remove : n<a.R
  text : rawMass (flatten x)+rawMass (rs.map (NativeReplacementTree.entry width side))<a.R
  height : 2*Nat.log 2 (optCount x+rs.length+1) ≤ a.heightBound
  sourceKind : ∀e∈flatten x,labelAllowed e.1
  sound : Sound orderOps x
  oldTree : optionPlaced a.B a.R top s 44 x
  oldReady : Healthy mode a top s.mem old
  rootReady : NativeMeasuredSplice.rootReady s.mem old 44 x
  entries : ∀r∈rs,readyAt a.R a.B bitBase width side r
  bits : bitPlane bitBase side s.mem rs
  inputWords : NativeNumericFormation.wordsAt s.mem q (buffer width rs)
  reg6 : s.mem 6=top
  reg45 : s.mem 45=i
  reg46 : s.mem 46=bitBase
  reg47 : s.mem 47=n
  reg48 : s.mem 48=a.C
  reg49 : s.mem 49=a.heightBound
  reg57 : s.mem 57=q+6*rs.length
  reg58 : s.mem 58=q
  reg59 : s.mem 59=a.jobs

end DynApproxIdx.Main.NativeCompiledParseEdit


