-- Prove2me | Definitions.hex_48.hex_e3.Def_DynApproxIdx_Main_NativeRefreshSampledPair
-- name    : DynApproxIdx_Main_NativeRefreshSampledPair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:01:38.434985+00:00
-- url     : https://prove2.me/theorems/48e3a29c-0dee-5b93-9424-9031144b9872
-- title:
--   Sampled two-fringe width refresh
-- statement:
--   A linked program executes both sampled fringes and refreshes the dictionary width plane on every tape. The proof preserves the coin count and complete query-side journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native substring fringe and query-side cache composition.

import Definitions.hex_81.hex_32.Def_DynApproxIdx_Main_NativeRefreshJournaledFringes
import Definitions.hex_14.hex_d1.Def_DynApproxIdx_Main_NativeRefreshLinkedFringes
import Definitions.hex_38.hex_60.Def_DynApproxIdx_Main_NativePureFringePairOutput

namespace DynApproxIdx.Main.NativeRefreshSampledPair
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeJointFringePartition NativePrepareBothFringeSides NativeFringeLayerController SubstringFringeView OrderedNameTable

def refreshAt (pc : ℕ) (mode : Pass) := endAt pc+(NativeExecuteJournaledPair.program mode).emit.size
def program (pc : ℕ) (mode : Pass) :=
  NativeRunSampledFringePair.program pc mode ++ NativeRefreshJournaledFringes.program.emit.code (refreshAt pc mode)

def Spec := ∀ (σ w N base top pc wb x y : ℕ) (a : Batch) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Args σ w N base top a p perm temp c →
  8*((NativeExecuteJournaledPair.program a.left.job.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(NativeRefreshJournaledFringes.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  a.left.header+11 ≤ p.persistentSide → a.left.header+11 < cap σ →
  128 ≤ wb → a.left.job.top+wordCharge a.N*a.n ≤ wb →
  wb+a.left.vocab.length+a.n ≤ a.left.job.plan.sideBase → (c.mem a.left.header).toNat=wb →
  NativePatchRelay.widthPlane wb (observe c).mem a.left.vocab →
  At P pc (program pc a.left.job.mode) → c.pc=pc →
  let b:=Joint a p perm temp ω c.coinPos
  let v:View:=⟨b.left.target,x,y,b.right.target⟩
  let trace:=visit p perm ω (ids a.left++ids a.right) temp c.coinPos
  (∀x∈v.left++v.right,x.spell.length < cap σ) →
  ∃ (cost words : ℕ) (g : NatState) (L : List ParseSymbol) (t : Table) (left right : Slab),
    cost ≤ NativeRunSampledFringePair.bound a+(NativeRefreshJournaledFringes.program.emit.size+2)*(3*v.fringe+9) ∧
    words ≤ wordCharge a.N*a.n ∧ let d:=run P ω c cost
    d.pc=refreshAt pc a.left.job.mode+NativeRefreshJournaledFringes.program.emit.size ∧ Matches g (view d) ∧
    Outputs b.left b.left.job.top words (cap σ) v g L t left right ∧ NativePatchRelay.widthPlane wb g.mem L ∧ L.length ≤ a.left.vocab.length+a.n ∧
    d.coinPos=trace.coins ∧ cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    (d.mem 60).toNat=top+trace.log.length ∧ logAt top trace.log (observe d).mem ∧
    d.mem 23=c.mem 23 ∧ d.mem 63=c.mem 63 ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < b.left.job.top ∨ b.left.job.top+words ≤ i) →
      (i < b.left.job.plan.dst ∨ b.left.job.last ≤ i) → (i < b.left.header+3 ∨ b.left.header+11 ≤ i) →
      (∀j∈ids a.left++ids a.right,i≠b.left.job.plan.sideBase+j) → (i < top ∨ top+trace.log.length ≤ i) →
      i∉trace.log → (i < wb ∨ wb+L.length ≤ i) → d.mem i=c.mem i) ∧
    (∀j<cost,¬IsCompleted P (run P ω c j)) ∧ ∀j≤cost,usedCells (run P ω c j) ≤ usedCells c+↑cost+↑(7*a.n)
end DynApproxIdx.Main.NativeRefreshSampledPair


