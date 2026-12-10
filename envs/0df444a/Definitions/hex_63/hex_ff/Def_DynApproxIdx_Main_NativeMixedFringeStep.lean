-- Prove2me | Definitions.hex_63.hex_ff.Def_DynApproxIdx_Main_NativeMixedFringeStep
-- name    : DynApproxIdx_Main_NativeMixedFringeStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:16:57.934035+00:00
-- url     : https://prove2.me/theorems/63ffaad1-f0d0-5af6-86aa-a4e2700574a9
-- title:
--   Complete physical mixed-directory transition
-- statement:
--   The physical controller reads the current pass, dispatches to the appropriate mode, and advances to the next row. It preserves the exact measured fringe header, cache and journal state, and prefix space bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_c9.hex_4c.Def_DynApproxIdx_Main_NativeMixedFringeBody

namespace DynApproxIdx.Main.NativeMixedFringeStep
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController NativeHalfFringeDispatch SubstringFringeView

def ControlReady {w : ℕ} (σ : ℕ) (C : NativeFringeDirectoryWalk.Context) (p : ℕ) (s : Config w) :=
  128 ≤ C.header ∧ C.header+12 < cap σ ∧ C.stop < cap σ ∧ 2*p < 2^w ∧ 2*C.stop < 2^w ∧
  (s.mem 23).toNat=p ∧ (s.mem 63).toNat=C.header ∧ (s.mem (C.header+11)).toNat=C.stop ∧
  8*(NativeFringePhaseControl.loadEnd.degree+1)*Nat.clog 2 (σ+3) ≤ w

def RestartSafe {w : ℕ} (C : NativeFringeDirectoryWalk.Context) (a : NativeFringePhaseRow.Row) (j : Layer)
    (Q : Context) (ω : ℕ→BitVec w) (s : Config w) :=
  let f:=NativeMixedFringeBody.invocation a j Q ω s.coinPos
  f.header=C.header ∧ ∀i,i=C.header+11 ∨ i=C.header+12 →
    (i < j.q+10 ∨ j.q+19 ≤ i) ∧ (i < j.out ∨ j.out+19 ≤ i) ∧
    (i < f.job.top ∨ f.job.top+j.work.space ≤ i) ∧ (i < f.job.plan.dst ∨ f.job.last ≤ i) ∧
    (i < Q.wb ∨ Q.wb+f.vocab.length+Work.total j.work ≤ i) ∧ NativeMixedFringeBody.otherFrame a j Q ω s i

def AfterSelect {w : ℕ} (C : NativeFringeDirectoryWalk.Context) (s u : Config w) :=
  ∀i,Outside 64 i → i≠54 → i≠55 → i≠56 → i≠58 →
    i∉NativeFringeDirectory.changed → i≠C.header+1 → i≠C.header+5 → i≠C.header+6 →
    (i < C.header+13 ∨ C.header+17 ≤ i) → u.mem i=s.mem i

def Ready {w : ℕ} (σ : ℕ) (C : NativeFringeDirectoryWalk.Context) (a : NativeFringePhaseRow.Row) (p : ℕ) (j : Layer) (Q : Context)
    (S : Finset ParseSymbol) (ω : ℕ→BitVec w) (s : Config w) :=
  ControlReady σ C p s ∧ NativeFringePhaseRow.Ready (cap σ) C p a j (observe s) ∧ C.out=j.out ∧ 2 < w ∧
  8*(NativeWordFringePhaseSelect.setupCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ 8*(NativeFringePhaseControl.advanceCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧
  ∀u:Config w,NativeFringePhaseRow.Prepared C p a j (observe u) → AfterSelect C s u → u.coinPos=s.coinPos →
    NativeMixedFringeBody.Ready σ a j Q C.header S ω u ∧ RestartSafe C a j Q ω u

def costBound (a : NativeFringePhaseRow.Row) (j : Layer) :=
  NativeFringePhaseControl.guardCost+NativeWordFringePhaseSelect.budget+NativeMixedFringeBody.budget a j+NativeFringePhaseControl.advanceCost

def Spec := ∀ (σ w pc p : ℕ) (C : NativeFringeDirectoryWalk.Context) (a : NativeFringePhaseRow.Row) (j : Layer) (Q : Context) (S : Finset ParseSymbol)
    (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  Ready σ C a p j Q S ω s → At P pc (NativeMixedFringeDirectory.code pc) → s.pc=pc →
  ∃ (cost words : ℕ) (u v : Config w) (z : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab),
    cost ≤ costBound a j ∧ let d:=run P ω s cost
    d.pc=pc ∧ NativeFringeDirectoryWalk.Header C (p+12) j.next (observe d) ∧
    AfterSelect C s u ∧ u.coinPos=s.coinPos ∧ NativeMixedFringeBody.Result σ a j Q ω u v words z L t left right ∧
    (∀i,Outside 64 i → i≠23 → d.mem i=v.mem i) ∧ d.coinPos=v.coinPos ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i < cost,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ cost,
      usedCells (run P ω s i) ≤ usedCells s+↑cost+↑(NativeMixedFringeBody.allowance a j)
end DynApproxIdx.Main.NativeMixedFringeStep


