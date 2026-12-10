-- Prove2me | Definitions.hex_6d.hex_9d.Def_DynApproxIdx_Main_NativePrepareSampledLayer
-- name    : DynApproxIdx_Main_NativePrepareSampledLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:08:39.901619+00:00
-- url     : https://prove2.me/theorems/6d9d72be-f9bf-5605-985f-31f36766a246
-- title:
--   Word-RAM input producer for a sampled substring level
-- statement:
--   The word RAM splits the current substring fringe against the persistent cut tree and loads the cache-plane addresses before coin sampling starts. It exposes the actual serialized task words and bounds preparation per instruction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native sampled substring layer controller.

import Definitions.hex_44.hex_34.Def_DynApproxIdx_Main_NativeHalfFringeViewAgreement

namespace DynApproxIdx.Main.NativePrepareSampledLayer
open DynBrooks RangeTree.RAM SignatureArena TemporarySideJournal NativeLazyParseSide NativeNumericFormation
open NativeFragmentSplit NativeFragmentEndpoint NativeSubstringLayerSplit NativeFringeLayerController NativeHalfFringeDispatch SubstringFringeView

def program := Cmd.seq (NativeSubstringLayerSplit.program .pairs) NativeFringeCacheArguments.program

def endAt (pc : ℕ) := pc+program.emit.size

def budget (j : Layer) := (program.emit.size+2)*(192*(NativeFragmentEndpoint.depth j.tree+1)+75)

def changed := NativeFragmentSplit.scratch ∪ NativeFringeCacheArguments.changed

def Ready {w : ℕ} (σ : ℕ) (j : Layer) (S : Finset ParseSymbol) (C : Context) (h : ℕ) (s : Config w) :=
  let m:=(TemporarySideJournal.observe s).mem
  j.step=.half S ∧ C.out=j.out ∧ 128 ≤ j.q ∧ j.q+19 ≤ j.out ∧ j.out+19 < cap σ ∧
  j.lp < cap σ ∧ j.rp < cap σ ∧ j.view.left.length < cap σ ∧ j.view.right.length < cap σ ∧
  j.view.first ≤ j.view.stop ∧ j.view.stop ≤ j.word.length ∧
  m 16=j.lp ∧ m 17=j.view.left.length ∧ m 18=j.rp ∧ m 19=j.view.right.length ∧ m 20=j.out ∧
  m 36=j.C ∧ m 37=j.q ∧ m 44=j.root ∧ m 45=j.view.first ∧ m 50=j.view.stop ∧ m 46=j.word.length ∧
  Frontier (cap σ) j.C j.q j.step j.decode j.name m j.root j.tree ∧
  128 ≤ h ∧ h+17 < cap σ ∧ (h+17 ≤ j.q+10 ∨ j.out+19 ≤ h) ∧ m 63=h ∧
  m (h+13)=C.planes.persistentSide ∧ m (h+14)=C.planes.persistentFlag ∧ m (h+15)=C.planes.querySide ∧ m (h+16)=C.planes.queryFlag ∧
  C.planes.persistentSide < cap σ ∧ C.planes.persistentFlag < cap σ ∧ C.planes.querySide < cap σ ∧ C.planes.queryFlag < cap σ

def SetUp {w : ℕ} (j : Layer) (C : Context) (s d : Config w) :=
  let v:=j.next
  wordsAt (TemporarySideJournal.observe d).mem j.out (j.jobs.words j.name) ∧ j.jobs.view j.step=v ∧
  v.fringe ≤ j.view.fringe+2 ∧ v.tokens (j.step.apply j.word)=j.step.apply (j.view.tokens j.word) ∧
  v.first ≤ v.stop ∧ v.stop ≤ (j.step.apply j.word).length ∧
  (d.mem 40).toNat=C.planes.persistentSide ∧ (d.mem 41).toNat=C.planes.persistentFlag ∧
  (d.mem 42).toNat=C.planes.querySide ∧ (d.mem 43).toNat=C.planes.queryFlag ∧
  d.input=s.input ∧ d.output=s.output ∧
  ∀i,Outside 64 i → i∉changed → (i < j.q+10 ∨ j.q+19 ≤ i) → (i < j.out ∨ j.out+(j.jobs.words j.name).length ≤ i) → d.mem i=s.mem i

def Spec := ∀ (σ w pc : ℕ) (j : Layer) (S : Finset ParseSymbol) (C : Context) (h : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  Ready σ j S C h s → 8*(program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  At P pc (program.emit.code pc) → s.pc=pc →
  ∃ n,n ≤ budget j ∧ (run P ω s n).pc=endAt pc ∧ SetUp j C s (run P ω s n) ∧
    (∀k < n,¬IsCompleted P (run P ω s k)) ∧ ∀k ≤ n,(run P ω s k).coinPos=s.coinPos ∧ usedCells (run P ω s k) ≤ usedCells s+↑n
end DynApproxIdx.Main.NativePrepareSampledLayer


