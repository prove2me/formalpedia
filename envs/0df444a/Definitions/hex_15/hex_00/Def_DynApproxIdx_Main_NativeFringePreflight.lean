-- Prove2me | Definitions.hex_15.hex_00.Def_DynApproxIdx_Main_NativeFringePreflight
-- name    : DynApproxIdx_Main_NativeFringePreflight
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:48:57.826389+00:00
-- url     : https://prove2.me/theorems/1500e455-5960-50f0-9332-91a313cdb6bf
-- title:
--   Static validity of substring directory setup
-- statement:
--   A directory entry supplies register operands and three header replacements. A static plan formulated using only those replacements implies the full validity of the physical layer for any state returned by the preparation command.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring pass setup and persistent frontier validation.

import Definitions.hex_1a.hex_50.Def_DynApproxIdx_Main_NativeFringeDirectoryWalk

namespace DynApproxIdx.Main.NativeFringePreflight
open NativeFringeDirectoryWalk NativeFringeLayerController NativeFringeLayerWidthStep NativeSubstringArmExecution
open NativeFragmentEndpoint NativeFragmentSplit NativeParseInfo SubstringFringeView RangeTree.RAM

def updated (C : Context) (a : NativeFringeDirectory.Row) (s : NatState) :=
  ((s.put (C.header+1) a.side).put (C.header+5) a.dst).put (C.header+6) a.limit

/-- All mathematical preconditions concern the current directory and three
header replacements. Register values are supplied by the actual setup command. -/
structure Plan (R : ℕ) (C : Context) (a : NativeFringeDirectory.Row) (j : Layer) (s : NatState) : Prop where
  headerLow : 128 ≤ C.header
  headerRegister : s.mem 63=C.header
  physical : 128 ≤ j.q ∧ j.q+19≤j.out ∧ j.out+19<R
  small : j.lp<R ∧ j.rp<R ∧ j.view.left.length<R ∧ j.view.right.length<R
  cuts : j.view.first≤j.view.stop ∧ j.view.stop≤j.word.length
  record : (a.companion,a.scratch,a.root,a.count)=(j.C,j.q,j.root,j.word.length)
  output : C.out=j.out
  header : C.header=j.work.first.header
  frontier : Frontier R j.C j.q j.step j.decode j.name (updated C a s).mem j.root j.tree
  conforms : j.work.matches j.jobs
  room : j.work.room R
  instruction : j.work.first.instruction=j.out+3
  jobs : j.work.all (fun b=>DataReady b R (updated C a s) ∧ b.job.last≤j.q ∧ (b.header+11≤j.q ∨ j.out+19≤b.header) ∧
    b.name=j.name ∧ b.job.mode=kind j.step ∧ NativeSubstringCompression.op b.job.mode b.partition=j.step)
  widths : NativePatchRelay.widthPlane C.width (updated C a s).mem j.work.first.vocab
  widthLow : 128 ≤ C.width
  heapCap : j.work.first.job.top+j.work.space≤C.width
  widthCap : C.width+high j≤j.work.first.job.plan.dst
  widthBase : s.mem C.header=C.width
  spellFit : ∀x∈j.next.left++j.next.right,x.spell.length<R

def Spec := ∀ (R : ℕ) (C : Context) (p : ℕ) (a : NativeFringeDirectory.Row) (j : Layer) (s d : NatState),
  Plan R C a j s →
  NativeFringeDirectory.Prepared d p C.header C.stop C.out a j.lp j.view.left.length j.rp j.view.right.length j.view.first j.view.stop →
  SetupFrame C s d → NativeFringeLayerWidthStep.Valid j R C.width d
end DynApproxIdx.Main.NativeFringePreflight


