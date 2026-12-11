-- Prove2me | Definitions.hex_c2.hex_e2.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:57:28.228737+00:00
-- url     : https://prove2.me/theorems/c2e28861-b0e4-5449-85c9-9409a3a0b64e
-- title:
--   The persistent non-letter image supplies the compiler's missing source-key premise
-- statement:
--   The physical edit compiler needs bounds, readiness, buffers, and a sound old table, as well as a restriction that old table keys are power or pair labels. When each persistent parse level carries that restriction, its selected level supplies the source-key fact; combining it with the remaining physical compiler facts yields the full directory-repair input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_ff.hex_73.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInput

namespace DynApproxIdx.Main.NativeParseLevelsCompilerInputNoLetter
open DynBrooks DirectoryParseRepair FixedScaleController NativeCompiledParseEdit NativeParseLevels
open NativeParseLevelsNoLetter NativeNumericFormation NativeReplacementTree
open OrderedNameTable NativeMeasuredSplice SignatureArena RangeTree.RAM MeasuredSequence NativeCompanionReplay

/-- The measured compiler's physical/runtime conditions other than the old table's key-kind
restriction. The latter is supplied by the strengthened persistent parse image. -/
structure PhysicalInput (mode : Pass) (a : Arena) (top q bitBase : ℕ) (x : Table)
    (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List NativeReplacementTree.Row)
    (old : Finset ℕ) (s : NatState) : Prop where
  arena : Enough a
  start : 128 ≤ top
  capacity : top + allocated x i n width side rs ≤ a.limit
  bufferBeyond : a.limit ≤ q
  sideBeyond : a.limit ≤ bitBase
  bufFit : q + 6*rs.length < a.R
  bitFit : bitBase < a.R
  rowsFit : rs.length + 2 < a.R
  count : optCount x + rs.length < a.R
  cut : i < a.R
  remove : n < a.R
  text : rawMass (flatten x) + rawMass (rs.map (NativeReplacementTree.entry width side)) < a.R
  height : 2*Nat.log 2 (optCount x + rs.length + 1) ≤ a.heightBound
  sound : Sound orderOps x
  oldTree : optionPlaced a.B a.R top s 44 x
  oldReady : Healthy mode a top s.mem old
  rootReady : NativeMeasuredSplice.rootReady s.mem old 44 x
  entries : ∀ r∈rs, readyAt a.R a.B bitBase width side r
  bits : bitPlane bitBase side s.mem rs
  inputWords : NativeNumericFormation.wordsAt s.mem q (buffer width rs)
  reg6 : s.mem 6 = top
  reg45 : s.mem 45 = i
  reg46 : s.mem 46 = bitBase
  reg47 : s.mem 47 = n
  reg48 : s.mem 48 = a.C
  reg49 : s.mem 49 = a.heightBound
  reg57 : s.mem 57 = q + 6*rs.length
  reg58 : s.mem 58 = q
  reg59 : s.mem 59 = a.jobs

def PhysicalInput.toCompiled {mode : Pass} {a : Arena} {top q bitBase : ℕ} {x : Table}
    {i n : ℕ} {width : ℕ → ℕ} {side : ℕ → Bool} {rs : List NativeReplacementTree.Row}
    {old : Finset ℕ} {s : NatState} (p : PhysicalInput mode a top q bitBase x i n width side rs old s)
    (hsource : ∀e∈flatten x,labelAllowed e.1) :
    NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old s := by
  exact {
    arena := p.arena, start := p.start, capacity := p.capacity,
    bufferBeyond := p.bufferBeyond, sideBeyond := p.sideBeyond, bufFit := p.bufFit,
    bitFit := p.bitFit, rowsFit := p.rowsFit, count := p.count, cut := p.cut,
    remove := p.remove, text := p.text, height := p.height, sourceKind := hsource,
    sound := p.sound, oldTree := p.oldTree, oldReady := p.oldReady,
    rootReady := p.rootReady, entries := p.entries, bits := p.bits,
    inputWords := p.inputWords, reg6 := p.reg6, reg45 := p.reg45, reg46 := p.reg46,
    reg47 := p.reg47, reg48 := p.reg48, reg49 := p.reg49, reg57 := p.reg57,
    reg58 := p.reg58, reg59 := p.reg59 }

def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j : ℕ) (op : FragmentPass) (a : Arena) (row : PassRow) (x : Table)
    (q bitBase i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j →
    DirectoryParseRepair.before j H D top U i n q rs.length row s.mem →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) old →
    a.jobs = 67*U → bitBase = DirectoryParseRepair.sideBase U H row →
    PhysicalInput (NativeParseInfo.kind op) a top q bitBase x i n width side rs old s →
    DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old s
end DynApproxIdx.Main.NativeParseLevelsCompilerInputNoLetter


