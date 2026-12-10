-- Prove2me | Definitions.hex_37.hex_c5.Def_DynApproxIdx_Main_NativeRefreshSampledSolo
-- name    : DynApproxIdx_Main_NativeRefreshSampledSolo
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:02:56.631804+00:00
-- url     : https://prove2.me/theorems/37c5c317-c7c2-56c2-abe4-7ac9ad44258d
-- title:
--   Sampled one-fringe width refresh
-- statement:
--   The sampled fringe program executes on every tape. It publishes the solo output and refreshes widths while preserving the query-side journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native substring fringe and query-side cache composition.

import Definitions.hex_48.hex_e3.Def_DynApproxIdx_Main_NativeRefreshSampledPair
import Definitions.hex_17.hex_8b.Def_DynApproxIdx_Main_NativePublishFringeSolo

namespace DynApproxIdx.Main.NativeRefreshSampledSolo
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeRealizeArmPartition NativeFringeLayerController SubstringFringeView OrderedNameTable

def publishAt (pc : ℕ) (mode : Pass) := NativePrepareSerializedSidePlan.endAt pc+(NativeExecuteJournaledArm.program mode).emit.size
def refreshAt (pc : ℕ) (mode : Pass) := publishAt pc mode+onlyLeft.emit.size
def program (pc : ℕ) (mode : Pass) :=
  NativeSampledFringeArm.program pc mode ++
    (onlyLeft.emit.code (publishAt pc mode) ++ NativeRefreshJournaledFringes.program.emit.code (refreshAt pc mode))

def Spec := ∀ (σ w N base top pc wb : ℕ) (a : Invocation) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  NativeRunSampledFringe.Args σ w N base top a p perm temp c →
  8*(onlyLeft.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(NativeRefreshJournaledFringes.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  a.header+11 ≤ p.persistentSide → a.header+11 < cap σ →
  128 ≤ wb → a.job.top+wordCharge a.job.N*a.job.n ≤ wb →
  wb+a.vocab.length+a.job.n ≤ a.job.plan.sideBase → (c.mem a.header).toNat=wb →
  NativePatchRelay.widthPlane wb (observe c).mem a.vocab →
  At P pc (program pc a.job.mode) → c.pc=pc →
  let b:=chosenArm a p perm temp ω c.coinPos
  let v:View:=⟨b.target,0,0,[]⟩
  let trace:=visit p perm ω (a.job.plan.items.map Prod.fst) temp c.coinPos
  (∀x∈v.left,x.spell.length < cap σ) →
  ∃ (cost words : ℕ) (g : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    cost ≤ NativeRunSampledFringe.bound a+3*(onlyLeft.emit.size+2)+(NativeRefreshJournaledFringes.program.emit.size+2)*(3*v.fringe+9) ∧
    words ≤ wordCharge a.job.N*a.job.n ∧ let d:=run P ω c cost
    d.pc=refreshAt pc a.job.mode+NativeRefreshJournaledFringes.program.emit.size ∧ Matches g (view d) ∧
    Outputs b b.job.top words (cap σ) v g L t left right ∧ NativePatchRelay.widthPlane wb g.mem L ∧ L.length ≤ a.vocab.length+a.job.n ∧
    d.coinPos=trace.coins ∧ cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    (d.mem 60).toNat=top+trace.log.length ∧ logAt top trace.log (observe d).mem ∧
    d.mem 23=c.mem 23 ∧ d.mem 63=c.mem 63 ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < b.job.top ∨ b.job.top+words ≤ i) →
      (i < b.job.plan.dst ∨ b.job.last ≤ i) → (i < b.header+3 ∨ b.header+11 ≤ i) →
      (∀j∈a.job.plan.items.map Prod.fst,i≠b.job.plan.sideBase+j) → (i < top ∨ top+trace.log.length ≤ i) →
      i∉trace.log → (i < wb ∨ wb+L.length ≤ i) → d.mem i=c.mem i) ∧
    (∀j<cost,¬IsCompleted P (run P ω c j)) ∧ ∀j≤cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*a.job.n)
end DynApproxIdx.Main.NativeRefreshSampledSolo


