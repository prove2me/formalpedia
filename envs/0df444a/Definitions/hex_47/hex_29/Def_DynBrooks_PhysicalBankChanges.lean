-- Prove2me | Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges
-- name    : DynBrooks_PhysicalBankChanges
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:52:34.17938+00:00
-- url     : https://prove2.me/theorems/47294dbb-f2be-5a9e-bd9d-dae59e3b7b1c
-- title:
--   Explicit finite word-RAM programs for shared-bank insertion and erasure
-- statement:
--   Relocatable block combinators build absolute jumps and certified static lengths. The two packed-storage programs include signed capacity checks, population updates, the odd directory, physical writes, all raw minimum and cache repairs, raw occupancy scans, page reclamation and a final cleanup of four fixed nonpayload sentinel words. All address constants are assembled by binary straight-line code. Their execution targets use a concrete uniform resource constant.
-- source:
--   Original finite physical realization of both population-changing compact sparse-bank writes. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_ec.hex_5a.Def_DynBrooks_ChangingBankWrites
import Definitions.hex_61.hex_b4.Def_DynBrooks_RawBankPageScan
import Definitions.hex_fe.hex_34.Def_DynBrooks_RawBankPageMinimum

namespace DynBrooks

/-- Finite ordinary instruction lists with certified lengths independent of the
embedding program counter. All branch destinations are absolute word-RAM PCs. -/
structure RelocatableBankBlock where
  size : ℕ
  emit : ℕ → Program
  length : ∀ entry, (emit entry).length=size

namespace RelocatableBankBlock

def simple (X : Program) : RelocatableBankBlock := ⟨X.length,fun _ => X,fun _ => rfl⟩

def seq (x y : RelocatableBankBlock) : RelocatableBankBlock where
  size := x.size+y.size
  emit e := x.emit e ++ y.emit (e+x.size)
  length e := by simp only [List.length_append,x.length,y.length]

def chain (xs : List RelocatableBankBlock) : RelocatableBankBlock := xs.foldr seq (simple [])

/-- Fall through to the false block, jump over it into the true block on a
negative word. Both arms rejoin at the instruction following the entire block. -/
def neg (r : ℕ) (yes no : RelocatableBankBlock) : RelocatableBankBlock where
  size := 2+no.size+yes.size
  emit e := [.bltz r (e+1+no.size+1)] ++ no.emit (e+1) ++
    [.jmp (e+1+no.size+1+yes.size)] ++ yes.emit (e+1+no.size+1)
  length e := by simp [no.length,yes.length]; omega

/-- Only registers zero and two are temporary. The tested word is unrestricted. -/
def zero (r : ℕ) (yes no : RelocatableBankBlock) : RelocatableBankBlock :=
  seq (simple [.one 0,.udiv 2 r r,.sub 2 2 0]) (neg 2 yes no)

def literal (r v : ℕ) : RelocatableBankBlock := simple (packedLiteral r v)

def allBanks (B : ℕ) (x : ℕ → RelocatableBankBlock) : RelocatableBankBlock := chain ((List.range B).map x)

def repairLoop : RelocatableBankBlock := ⟨29,tournamentRepairBlock,fun _ => rfl⟩

end RelocatableBankBlock

namespace PhysicalBankChanges

open RelocatableBankBlock

/-- The four sentinel metadata words are zero at source instruction boundaries.
They hold the chosen page, its odd bucket, the previous last row, and its parent
across repair calls. They are distinct for every addressed nonempty bank family. -/
def row (R B : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) 0 2
def bucket (R B : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) 0 3
def last (R B : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*B)
def parent (R B : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*B+1)

def wordCopy (dst src : ℕ) : Instr := .bor dst src src

def guard (R B : ℕ) : RelocatableBankBlock := chain [literal 12 (sharedBankGuard R B),
  simple [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12],neg 4 (simple [.halt]) (simple [])]

def identify (R B : ℕ) : RelocatableBankBlock := chain [
  simple [.one 0,.bor (bucket R B) 6 0,.load 18 (bucket R B)],literal 14 (2*sharedBankStride B),
  simple [.udiv (row R B) 18 14]]

def counterUpdate (R b : ℕ) (grow : Bool) : RelocatableBankBlock :=
  let count := packedCountReg R b
  simple (if grow then [.one 0,.add 28 28 0,.add count count 0] else [.one 0,.sub 28 28 0,.sub count count 0])

def payloadUpdate (R B b : ℕ) : RelocatableBankBlock := chain [
  literal 8 (payloadLane (sharedBankBase R B) b),simple bankPayloadPutBlock,simple bankPageMinimumBlock]

def repair (R B b sourceRow : ℕ) : RelocatableBankBlock :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  chain [simple [wordCopy 2 sourceRow],literal 8 (2*stride),literal 12 (packedPageField base stride 0 (4*b+2)),
    literal 16 (packedPageField base stride 0 (sharedCacheField B b)),literal 24 2,
    simple [.one 4,.sub 26 4 4,.sub 14 26 4],repairLoop]

def repairAll (R B sourceRow : ℕ) : RelocatableBankBlock := allBanks B (fun b => repair R B b sourceRow)

/-- Append a zero row, write its odd directory and bucket header, and set each
raw local-minimum word to the largest unsigned word. The new caches are already
physical zero and each pair of payloads is already empty. -/
def allocate (R B : ℕ) : RelocatableBankBlock :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  chain [simple [.one 0,.add 30 30 0,wordCopy (row R B) 30],literal 14 (2*stride),
    simple [.mul 18 30 14,.store (bucket R B) 18],literal 4 (packedPageField base stride 0 (4*B)),
    simple [.add 4 4 18,.store 4 (bucket R B)],literal 4 (packedPageField base stride 0 2),
    simple [.add 4 4 18,.one 0,.sub 2 0 0,.sub 2 2 0],literal 12 8,
    allBanks B (fun _ => simple [.store 4 2,.add 4 4 12])]

/-- Remove the physical last cache cell in each bank before repairing its
parent under the shorter active length. Page-owned fields are handled by the
separate relocation routine. -/
def clearLastCaches (R B : ℕ) : RelocatableBankBlock :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  chain [literal 14 (2*stride),simple [.mul 18 (last R B) 14],literal 4 (packedPageField base stride 0 (sharedCacheField B 0)),
    simple [.add 4 4 18,.sub 2 4 4],literal 12 2,allBanks B (fun _ => simple [.store 4 2,.add 4 4 12])]

def compact (R B : ℕ) : RelocatableBankBlock :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  chain [literal 16 (2*stride),simple [.mul 18 (last R B) 16,.mul 14 (row R B) 16],literal 12 (2*base),
    simple [.add 2 18 12,.add 4 14 12],literal 16 (8*B),
    simple [.add 18 2 16,.load 10 18,wordCopy 12 (bucket R B)],literal 6 2,
    simple [.sub 8 8 8],simple (relocatePageBlock (4*B+1))]

def retire (R B b : ℕ) : RelocatableBankBlock := chain [
  repair R B b (row R B),simple [wordCopy (last R B) 30,.one 0,.sub 30 30 0],literal 14 2,
  simple [.udiv (parent R B) (last R B) 14],clearLastCaches R B,repairAll R B (parent R B),compact R B,
  simple [.sub 16 30 (row R B)],neg 16 (simple []) (repairAll R B (row R B))]

def insert (R B b : ℕ) : RelocatableBankBlock := chain [guard R B,identify R B,counterUpdate R b true,
  zero (row R B) (chain [allocate R B,payloadUpdate R B b,repairAll R B (row R B)])
    (seq (payloadUpdate R B b) (repair R B b (row R B)))]

def erase (R B b : ℕ) : RelocatableBankBlock := chain [identify R B,counterUpdate R b false,payloadUpdate R B b,
  literal 8 (2*sharedBankBase R B),simple (bankPageScanBlock B),zero 12 (retire R B b) (repair R B b (row R B))]

def finish (R B done : ℕ) : RelocatableBankBlock :=
  let r := row R B
  let q := bucket R B
  let l := last R B
  let p := parent R B
  simple [.sub r r r,.sub q q q,.sub l l l,.sub p p p,.jmp done]

def chunk (R B : ℕ) (grow : Bool) (b done : ℕ) : RelocatableBankBlock :=
  seq (if grow then insert R B b else erase R B b) (finish R B done)

def code (R B : ℕ) (grow : Bool) (b e done : ℕ) : Program := (chunk R B grow b done).emit e

def span (R B : ℕ) : ℕ := (Finset.range B).sup fun b => max (chunk R B true b 0).size (chunk R B false b 0).size

/-- For a fixed bank family this allows its entire static body, all ancestor
iterations, and the initial finite arena footprint as a resource constant. -/
def factor (R B : ℕ) : ℝ := ((100*(B+1)*(span R B+sharedBankBase R B+sharedBankStride B+10) : ℕ):ℝ)

/-- Direction-specific semantic verification of the explicit word-RAM code.
Inputs, capacity failure, continuations and resource obligations agree exactly
with the population-changing sparse-bank compiler interface. -/
def Executes (R B : ℕ) (grow : Bool) : Prop :=
  ∀ b<B, ∀ (P : Program) (e done w : ℕ) (ω : ℕ → BitVec w) (s : Config w) (cells : (ℕ × ℕ) →₀ BitVec w),
    1<w → s.pc=e → SharedBankStorage R B w cells s.mem → PackedCodeAt P e (code R B grow b e done) →
    (s.mem 8).toNat=payloadLane (sharedBankBase R B) b →
    let key := (s.mem 6).toNat
    let v := s.mem 10
    let old := cells (b,key)
    s.mem 20=old → (if grow then old=0 ∧ v≠0 else old≠0 ∧ v=0) →
    bankWriteResult R B (factor R B) P ω s done cells (cells.update (b,key) v)

end PhysicalBankChanges

end DynBrooks


