-- Prove2me | Definitions.hex_b1.hex_fd.Def_DynApproxIdx_Main_NativeFringePhaseRow
-- name    : DynApproxIdx_Main_NativeFringePhaseRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:12:53.97616+00:00
-- url     : https://prove2.me/theorems/b1fd2efd-30b6-5a7d-90cf-6088f357dc08
-- title:
--   Physical substring directory row with phase-specific cache planes
-- statement:
--   Read one extended directory row into the splitter registers and the fixed cache header. The proof preserves the other high cells and the ongoing journal state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_32.hex_21.Def_DynApproxIdx_Main_NativeRunJournaledLayer
import Definitions.hex_1a.hex_50.Def_DynApproxIdx_Main_NativeFringeDirectoryWalk

namespace DynApproxIdx.Main.NativeFringePhaseRow
open DynBrooks RangeTree.RAM SignatureArena NativeNumericFormation TemporarySideJournal NativeFringeLayerController SubstringFringeView

structure Row where
  directory : NativeFringeDirectory.Row
  plane : Planes

def Row.tail (a : Row) := [a.plane.persistentSide,a.plane.persistentFlag,a.plane.querySide,a.plane.queryFlag]
def Row.words (a : Row) := a.directory.words++a.tail

def copy (i : ℕ) := Cmd.store (pointer 63 (13+i)) (cell 23 (8+i))
def copyPlanes := Cmd.seq (copy 0) (.seq (copy 1) (.seq (copy 2) (copy 3)))
def prepare := Cmd.seq NativeFringeDirectory.prepare copyPlanes

def Ready (R : ℕ) (C : NativeFringeDirectoryWalk.Context) (p : ℕ) (a : Row) (j : Layer) (s : NatState) :=
  NativeFringeDirectoryWalk.Header C p j.view s ∧
  (128 ≤ C.header ∧ C.header+18 ≤ p ∧ p+12 ≤ C.stop ∧ C.stop < R ∧ 128 ≤ C.out ∧ C.out+3 < R) ∧
  wordsAt s.mem p a.words ∧ (∀n∈a.words,n < R) ∧
  s.mem (C.header+9)=j.lp ∧ s.mem (C.header+7)=j.rp ∧
  j.lp < R ∧ j.rp < R ∧ j.view.left.length < R ∧ j.view.right.length < R ∧ j.view.first < R ∧ j.view.stop < R

def Prepared (C : NativeFringeDirectoryWalk.Context) (p : ℕ) (a : Row) (j : Layer) (s : NatState) :=
  NativeFringeDirectory.Prepared s p C.header C.stop C.out a.directory j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop ∧
  wordsAt s.mem (C.header+13) a.tail

def Frame (C : NativeFringeDirectoryWalk.Context) (s d : NatState) :=
  ∀i,i∉NativeFringeDirectory.changed → i≠C.header+1 → i≠C.header+5 → i≠C.header+6 →
    (i < C.header+13 ∨ C.header+17 ≤ i) → d.mem i=s.mem i

def Spec := (∀ (R : ℕ) (C : NativeFringeDirectoryWalk.Context) (p : ℕ) (a : Row) (j : Layer) (s : NatState),
  Ready R C p a j s → ∃ d,BEval R prepare s 21 d ∧ Prepared C p a j d ∧ Frame C s d ∧ d.input=s.input ∧ d.output=s.output) ∧ prepare.room
end DynApproxIdx.Main.NativeFringePhaseRow


