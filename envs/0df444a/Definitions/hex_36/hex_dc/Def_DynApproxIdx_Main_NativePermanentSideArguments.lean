-- Prove2me | Definitions.hex_36.hex_dc.Def_DynApproxIdx_Main_NativePermanentSideArguments
-- name    : DynApproxIdx_Main_NativePermanentSideArguments
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:27:34.026019+00:00
-- url     : https://prove2.me/theorems/36dcd15d-094a-5906-852e-2efb0cb39d96
-- title:
--   Load a persistent partition sampling job
-- statement:
--   The native loader uses the stored workspace and published descriptor slab to construct the immediate parent-ID scan inputs. It does not write any high memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader

namespace DynApproxIdx.Main.NativePermanentSideArguments
open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeAdvanceEditPatchHeader
open TemporarySideJournal NativeLazyParseSide NativeEmittedSidePackets NativeFragmentSplit

structure Workspace where
  emptySide : ℕ
  emptyFlag : ℕ
  side : ℕ
  flag : ℕ
  packets : ℕ
  work : ℕ
  journal : ℕ

def Workspace.words (w : Workspace) := [w.emptySide,w.emptyFlag,w.side,w.flag,w.packets,w.work,w.journal]
def Workspace.planes (w : Workspace) : Planes := ⟨w.emptySide,w.emptyFlag,w.side,w.flag⟩
def layoutAddress (base U : ℕ) := base+4*U
def addr : Expr := loadWord patchBase+4*loadWord (header+7)
def field (i : ℕ) := Expr.load (addr+Expr.lit i)

def args (x : Window) : List (ℕ×Expr) :=
  [(40,field 0),(41,field 1),(42,field 2),(43,field 3),(35,field 4),(57,field 4),(59,field 5),(60,field 6),
    (30,loadWord (startField x)),(29,loadWord (startField x)+6*loadWord (startField x+1))]
def program (x : Window) := assigns (args x)
def changed : Finset ℕ := {29,30,35,40,41,42,43,57,59,60}

def Loaded (w : Workspace) (src n : ℕ) (s : NatState) :=
  s.mem 40=w.emptySide ∧ s.mem 41=w.emptyFlag ∧ s.mem 42=w.side ∧ s.mem 43=w.flag ∧
  s.mem 35=w.packets ∧ s.mem 57=w.packets ∧ s.mem 59=w.work ∧ s.mem 60=w.journal ∧ s.mem 30=src ∧ s.mem 29=src+6*n

def Spec := (∀ (R base U src n : ℕ) (x : Window) (w : Workspace) (s : NatState),
  159 < R → 128 ≤ base → layoutAddress base U+7 < R → src+6*n < R →
  s.mem patchBase=base → s.mem (header+7)=U → s.mem (startField x)=src → s.mem (startField x+1)=n →
  NativeNumericFormation.wordsAt s.mem (layoutAddress base U) w.words → (∀i∈w.words,i < R) →
  ∃ d,BEval R (program x) s 10 d ∧ Loaded w src n d ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉changed → d.mem i=s.mem i) ∧ ∀x,(program x).room
end DynApproxIdx.Main.NativePermanentSideArguments


