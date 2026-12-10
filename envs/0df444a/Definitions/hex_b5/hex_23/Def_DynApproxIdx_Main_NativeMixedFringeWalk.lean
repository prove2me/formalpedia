-- Prove2me | Definitions.hex_b5.hex_23.Def_DynApproxIdx_Main_NativeMixedFringeWalk
-- name    : DynApproxIdx_Main_NativeMixedFringeWalk
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:18:21.191841+00:00
-- url     : https://prove2.me/theorems/b523a75f-6b88-538a-919d-5272d1934d31
-- title:
--   Complete mixed physical substring directory traversal
-- statement:
--   Under the explicit schedule invariant, one word RAM traverses all deterministic run and sampled half levels. On every tape the output has the exact compressed tokens, two-word directory guard behavior, measured fringe growth and bounded space at each prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_63.hex_ff.Def_DynApproxIdx_Main_NativeMixedFringeStep

namespace DynApproxIdx.Main.NativeMixedFringeWalk
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController SubstringFringeView

structure Context (w : ℕ) where
  σ : ℕ
  pc : ℕ
  directory : NativeFringeDirectoryWalk.Context
  P : Program
  ω : ℕ → BitVec w

abbrev Acceptance (w : ℕ) := View → List ParseSymbol → Config w → Prop

def applyPasses (ps : List FragmentPass) (word : List ParseSymbol) :=
  ps.foldl (fun u op=>op.apply u) word

def Stable {w : ℕ} (s d : Config w) :=
  (∀i,Outside 64 i → i≠54 → i≠58 → d.mem i=s.mem i) ∧
  d.coinPos=s.coinPos ∧ d.input=s.input ∧ d.output=s.output

def Effect {w : ℕ} (K : Context w) (a : NativeFringePhaseRow.Row) (p : ℕ) (j : Layer) (Q : NativeHalfFringeDispatch.Context) (s d : Config w) :=
  d.pc=K.pc ∧ NativeFringeDirectoryWalk.Header K.directory (p+12) j.next (observe d) ∧
  ∃ (words : ℕ) (u v : Config w) (z : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (left right : Slab),
    NativeMixedFringeStep.AfterSelect K.directory s u ∧ u.coinPos=s.coinPos ∧
    NativeMixedFringeBody.Result K.σ a j Q K.ω u v words z L t left right ∧
    (∀i,Outside 64 i → i≠23 → d.mem i=v.mem i) ∧ d.coinPos=v.coinPos ∧ d.input=s.input ∧ d.output=s.output

inductive Schedule {w : ℕ} (K : Context w) (finish : Acceptance w) :
    List FragmentPass → ℕ → View → List ParseSymbol → Config w → ℕ → ℕ → Prop where
  | done {v word s} :
      NativeMixedFringeStep.ControlReady K.σ K.directory K.directory.stop s → (∀d,Stable s d → finish v word d) → Schedule K finish [] K.directory.stop v word s 0 0
  | more {op ps p v word s a j Q S time slack} :
      j.step=op → j.view=v → j.word=word → NativeMixedFringeStep.Ready K.σ K.directory a p j Q S K.ω s → (∀d,Effect K a p j Q s d → Schedule K finish ps (p+12) j.next (op.apply word) d time slack) → Schedule K finish (op::ps) p v word s (NativeMixedFringeStep.costBound a j+time) (NativeMixedFringeBody.allowance a j+slack)

def Spec := ∀ (w : ℕ) (K : Context w) (finish : Acceptance w) (ps : List FragmentPass) (p : ℕ) (v : View)
    (word : List ParseSymbol) (s : Config w) (time slack : ℕ),
  Schedule K finish ps p v word s time slack → At K.P K.pc (NativeMixedFringeDirectory.code K.pc) → s.pc=K.pc → ∃ (cost : ℕ) (v' : View),cost ≤ time+NativeFringePhaseControl.guardCost ∧
    let d:=run K.P K.ω s cost
    d.pc=NativeMixedFringeDirectory.exitAt K.pc ∧ (d.mem 23).toNat=K.directory.stop ∧ finish v' (applyPasses ps word) d ∧
    v'.tokens (applyPasses ps word)=applyPasses ps (v.tokens word) ∧ v'.fringe ≤ v.fringe+2*ps.length ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i < cost,¬IsCompleted K.P (run K.P K.ω s i)) ∧ ∀i ≤ cost,
      usedCells (run K.P K.ω s i) ≤ usedCells s+↑cost+↑slack
end DynApproxIdx.Main.NativeMixedFringeWalk


