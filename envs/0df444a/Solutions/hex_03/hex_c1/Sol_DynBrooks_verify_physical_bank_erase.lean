-- Prove2me | solution 1 for DynBrooks.verify_physical_bank_erase
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:30:11.153793+00:00
-- url     : https://prove2.me/submissions/16ede358-344c-40f0-acac-2bd09d17b237

import Definitions.hex_7d.hex_f7.Def_DynBrooks_InstalledBankBranches
import Definitions.hex_8c.hex_de.Def_DynBrooks_InstalledBankGuard
import Definitions.hex_d6.hex_53.Def_DynBrooks_InstalledBankMetadata
import Definitions.hex_80.hex_4b.Def_DynBrooks_InstalledBankPayload
import Definitions.hex_c9.hex_1e.Def_DynBrooks_InstalledBankRepair
import Definitions.hex_de.hex_3d.Def_DynBrooks_InstalledBankRepairAll
import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges
import Definitions.hex_a2.hex_ea.Def_DynBrooks_PhysicalBankSuccess
import Definitions.hex_28.hex_8b.Def_DynBrooks_RelocatePage
import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan
import Definitions.hex_4a.hex_03.Def_DynBrooks_StableBankImage

namespace DynBrooks.PhysicalBankChanges

/-- The two concrete arms and their entry labels in the original emitted insert. -/
def existingArm (R B b : ℕ) := (payloadUpdate R B b).seq (repair R B b (row R B))
def newArm (R B b : ℕ) := RelocatableBankBlock.chain [allocate R B,payloadUpdate R B b,repairAll R B (row R B)]
def existingEntry (R B b e : ℕ) := e+(guard R B).size+(identify R B).size+(counterUpdate R b true).size+4
def newEntry (R B b e : ℕ) := existingEntry R B b e+(existingArm R B b).size+1
def insertJoin (R B b e : ℕ) := newEntry R B b e+(newArm R B b).size

/-- All state at either real insertion arm, including the updated global and
per-bank counts. The source bank state at entry is only disturbed in the
explicit working cells, two counts, and two transient sentinel fields. -/
def InsertPrepared {w} (R B b : ℕ) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) : Prop :=
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let after := cells.update (b,k) (s.mem 10)
  let A := packedPageField (sharedBankBase R B) (sharedBankStride B)
  d.mem 6=s.mem 6 ∧ d.mem 10=s.mem 10 ∧
  d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages q) ∧ (d.mem (bucket R B)).toNat=q ∧
  d.mem 28=BitVec.ofNat w after.support.card ∧ d.mem 30=s.mem 30 ∧
  (∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a)) ∧
  BankPayloadView (sharedBankBase R B) B d cells ∧
  (∀ a,a%2=1 → d.mem a=s.mem a) ∧ (∀ j,0<j → ∀ g,g<sharedBankStride B → d.mem (A j g)=s.mem (A j g)) ∧
  ∀ a,a∉({0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}:Finset ℕ) → d.mem a=s.mem a

/-- Physical insertion success entry and machine-checked placements for
both alternatives, the skip jump and the final sentinel cleanup. -/
def InstalledInsertEntrySpec : Prop :=
  ∀ (R B b e done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let v := s.mem 10
    2 ≤ w → b<B → s.pc=e → PackedCodeAt P e (code R B true b e done) → cells (b,k)=0 → v≠0 →
    bankFits (sharedBankGuard R B) w (cells.update (b,k) v).support.card →
    PackedCodeAt P (existingEntry R B b e) ((existingArm R B b).emit (existingEntry R B b e)) ∧
    P[existingEntry R B b e+(existingArm R B b).size]?=some (.jmp (insertJoin R B b e)) ∧
    PackedCodeAt P (newEntry R B b e) ((newArm R B b).emit (newEntry R B b e)) ∧
    PackedCodeAt P (insertJoin R B b e) ((finish R B done).emit (insertJoin R B b e)) ∧
    ∃ t : ℕ, t ≤ (guard R B).size+(identify R B).size+(counterUpdate R b true).size+4 ∧
      let d := run P ω s t
      d.pc=(if q∈st.pages then existingEntry R B b e else newEntry R B b e) ∧
      InsertPrepared R B b s d cells st ∧
      ∀ u<t,e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<existingEntry R B b e

end DynBrooks.PhysicalBankChanges

namespace DynBrooks

/-- Literal loads and straight-line native memory actions shared by allocation,
last-cache cleanup and swap-delete. A literal names a nonzero register because
the native binary-literal routine also reserves register zero. -/
inductive BankWordAction where
  | literal (dst val : ℕ)
  | one (dst : ℕ)
  | copy (dst src : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | mul (dst left right : ℕ)
  | load (dst ptr : ℕ)
  | store (ptr src : ℕ)
  deriving DecidableEq

namespace BankWordAction

def valid : BankWordAction → Prop
  | .literal d _ => d≠0
  | _ => True

def emit : BankWordAction → Program
  | .literal d n => packedLiteral d n
  | .one d => [.one d]
  | .copy d r => [PhysicalBankChanges.wordCopy d r]
  | .add d x y => [.add d x y]
  | .sub d x y => [.sub d x y]
  | .mul d x y => [.mul d x y]
  | .load d p => [.load d p]
  | .store p s => [.store p s]

def applyMem {w} (op : BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  match op with
  | .literal d n => Function.update (Function.update m 0 1) d (BitVec.ofNat w n)
  | .one d => Function.update m d 1
  | .copy d r => Function.update m d (m r)
  | .add d x y => Function.update m d (m x+m y)
  | .sub d x y => Function.update m d (m x-m y)
  | .mul d x y => Function.update m d (m x*m y)
  | .load d p => Function.update m d (m (m p).toNat)
  | .store p s => Function.update m (m p).toNat (m s)

def code (ops : List BankWordAction) : Program := ops.flatMap emit

def execute {w} (ops : List BankWordAction) (m : ℕ → BitVec w) : ℕ → BitVec w :=
  ops.foldl (fun m op => op.applyMem m) m

end BankWordAction

/-- An entire action list is its concrete word-memory function at the last
tick, including dynamic indirect stores and every literal's scratch word.
The PC advances exactly once per real instruction in every initial segment. -/
def NativeWordActionsSpec : Prop :=
  ∀ (ops : List BankWordAction), (∀op∈ops, op.valid) → ∀ (P : Program) (e w : ℕ)
    (ω : ℕ → BitVec w) (s : Config w), s.pc=e → PackedCodeAt P e (BankWordAction.code ops) →
    (run P ω s (BankWordAction.code ops).length).mem=BankWordAction.execute ops s.mem ∧
    ∀u ≤ (BankWordAction.code ops).length,(run P ω s u).pc=e+u

end DynBrooks

namespace DynBrooks
/-- Before moving the page, its payload and header still occupy the last row
while the tournament caches already use the shortened length. -/
def retiringBankField {w} (B : ℕ) (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w)
    (cache : ℕ → ℕ → ℕ) (j f : ℕ) : BitVec w :=
  if 0<j ∧ 4*B<f then tournamentCacheWord w (pages.length-1) (cache (f-(4*B+1))) j
  else sharedLaneWord B pages cells cache j f

def retireLocalCache {w} (pages : List ℕ) (after : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (target row a : ℕ) :=
  if a=target then refreshTournament pages.length (sharedRowKeys after pages a) (cache a) row else cache a

def retireParentCache {w} (pages : List ℕ) (after : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (target row a : ℕ) :=
  refreshTournament (pages.length-1) (sharedRowKeys after pages a) (retireLocalCache pages after cache target row a) (pages.length/2)

/-- The four retirement stages coincide with the prescribed page order and all-bank
cache functions. The retired index is one-based in the arena. -/
def RetiringBankLayoutSpec : Prop :=
  (∀ (w B b k : ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w), directorySlot k∈pages → bankPageOccupied B (cells.update (b,k) v) (directorySlot k)=false →
    let n := pages.length
    let i := pages.idxOf (directorySlot k)+1
    let after := cells.update (b,k) v
    let L := afterBankPages B cells pages b k v
    let localEdit := retireLocalCache pages after cache b i
    let parentEdit := retireParentCache pages after cache b i
    L.length=n-1 ∧
    (∀j f, f<sharedBankStride B → retiringBankField B pages after localEdit j f=
      if j=n ∧ 4*B<f then 0 else sharedLaneWord B pages after localEdit j f) ∧
    (∀j f, f<sharedBankStride B → retiringBankField B pages after parentEdit j f=
      if 0<j ∧ 4*B<f then tournamentCacheWord w (n-1) (parentEdit (f-(4*B+1))) j
      else retiringBankField B pages after localEdit j f) ∧
    (∀j f, f<sharedBankStride B → sharedLaneWord B L after parentEdit j f=
      if f≤4*B then
        if j=n then 0 else if j=i then retiringBankField B pages after parentEdit n f else retiringBankField B pages after parentEdit j f
      else retiringBankField B pages after parentEdit j f) ∧
    (∀ a, afterBankCache B cells pages cache b k v a =
      if i<n then refreshTournament (n-1) (sharedRowKeys after L a) (parentEdit a) i else parentEdit a)) ∧
  ∀ (w B : ℕ) (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
      (j f : ℕ), f<sharedBankStride B → 0<j → j≤pages.length-1 →
      retiringBankField B pages cells cache j f=sharedLaneWord B pages cells cache j f
end DynBrooks

namespace DynBrooks
/-- The selected last row is cleared in every bank before shrinking the tournament. -/
def LastBankCacheClearSpec : Prop :=
  ∀ (R B e w n : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let x := PhysicalBankChanges.clearLastCaches R B
    0<B → s.pc=e → PackedCodeAt P e (x.emit e) →
    s.mem (PhysicalBankChanges.last R B)=BitVec.ofNat w n →
    bankFits (sharedBankGuard R B) w n →
    let d := run P ω s x.size
    (∀ b<B, d.mem (F n (sharedCacheField B b))=0) ∧
    (∀ a, a∉({0,2,4,12,14,18} : Finset ℕ) → (∀ b<B,a≠F n (sharedCacheField B b)) → d.mem a=s.mem a) ∧
    ∀ u ≤ x.size,(run P ω s u).pc=e+u
end DynBrooks

namespace DynBrooks
/-- Moving a last bank page changes the two odd directory words and the page-owned
fields only. Cached subtree minima stay at their physical tree positions. -/
def InstalledBankCompactionSpec : Prop :=
  ∀ (R B e w n i : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w),
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let moved := (s.mem (F n (4*B))).toNat
    let retired := (s.mem (PhysicalBankChanges.bucket R B)).toNat
    let x := PhysicalBankChanges.compact R B
    0<B → 0< i → i≤n → bankFits (sharedBankGuard R B) w n → s.pc=e → PackedCodeAt P e (x.emit e) →
    s.mem (PhysicalBankChanges.last R B)=BitVec.ofNat w n →
    s.mem (PhysicalBankChanges.row R B)=BitVec.ofNat w i → moved%2=1 → retired%2=1 →
    let d := run P ω s x.size
    (∀ a, a%2=1 → d.mem a =
      if a=retired then 0 else if a=moved then BitVec.ofNat w (2*sharedBankStride B*i) else s.mem a) ∧
    (∀ j f, f<sharedBankStride B → d.mem (F j f) =
      if f≤4*B then if j=n then 0 else if j=i then s.mem (F n f) else s.mem (F j f) else s.mem (F j f)) ∧
    (∀ a, 28 ≤ a → a%2=0 → (∀ j, 0<j → ∀ f, f≤4*B → a≠F j f) → d.mem a=s.mem a) ∧
    ∀ u ≤ x.size,(run P ω s u).pc=e+u
end DynBrooks

namespace DynBrooks.PhysicalBankChanges

/-- State during deletion, once the new payload and local row key are visible
and before compact retirement. Both stored population counts already reflect
the deletion. The positive arena is canonical for the original compact order
and the supplied cache. The only transient sentinel values are the selected
physical row and its odd bucket. -/
structure EraseBankState {w} (R B b : ℕ) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) (cache : ℕ → ℕ → ℕ) : Prop where
  rowWord : d.mem (row R B)=BitVec.ofNat w (st.pages.idxOf (directorySlot (s.mem 6).toNat)+1)
  bucketWord : (d.mem (bucket R B)).toNat=directorySlot (s.mem 6).toNat
  sizeWord : d.mem 28=BitVec.ofNat w (cells.update (b,(s.mem 6).toNat) (s.mem 10)).support.card
  pageWord : d.mem 30=BitVec.ofNat w st.pages.length
  counts : ∀a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation (cells.update (b,(s.mem 6).toNat) (s.mem 10)) a)
  directory : ∀a,a%2=1 → d.mem a=s.mem a
  arena : ∀j,0<j → ∀f,f<sharedBankStride B → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j f)=
    sharedLaneWord B st.pages (cells.update (b,(s.mem 6).toNat) (s.mem 10)) cache j f
  core : ∀a<R,d.mem (packedCoreReg a)=s.mem (packedCoreReg a)
  sentinel : ∀f,f<sharedBankStride B → f≠2 → f≠3 →
    d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 f)=0

/-- Both deletion alternatives begin with exactly the same installed repair
of the old selected row. Repair composes with the entire transient invariant
and changes only the chosen bank's cache along that row's path. -/
def EraseBankFirstRepairSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s start : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let after := cells.update (b,k) (s.mem 10)
    let x := repair R B b (row R B)
    let C := retireLocalCache st.pages after st.cache b i
    2≤w → b<B → q∈st.pages → start.pc=e → PackedCodeAt P e (x.emit e) → EraseBankState R B b s start cells st st.cache →
    ∃ t : ℕ, t≤x.size+29*(tournamentPath i).length+2 ∧
      let d := run P ω start t
      d.pc=e+x.size ∧ EraseBankState R B b s d cells st C ∧
      ∀u<t,e≤(run P ω start u).pc ∧ (run P ω start u).pc<e+x.size

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges

/-- The deletion entry block identifies the existing live row and performs a
genuine unsigned predecessor on the total population and selected bank.
It preserves the original payload image, all directory entries, the full
positive arena and every other protected cell before the physical deletion. -/
def InstalledEraseStartSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let x := identify R B
    let y := counterUpdate R b false
    0<w → b<B → s.pc=e → PackedCodeAt P e (x.emit e) → PackedCodeAt P (e+x.size) (y.emit (e+x.size)) →
    cells (b,k)≠0 → s.mem 10=0 →
    let d := run P ω s (x.size+y.size)
    InsertPrepared R B b s d cells st ∧ directorySlot k∈st.pages ∧
      ∀u≤x.size+y.size,(run P ω s u).pc=e+u

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges

/-- Writing the erased word and recomputing its local key initializes the
complete transient storage for either deletion branch. The word view and
the input key survive for the following occupancy scan. -/
def InstalledErasePayloadSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let x := payloadUpdate R B b
    0<w → b<B → directorySlot k∈st.pages → pre.pc=e → PackedCodeAt P e (x.emit e) → InsertPrepared R B b s pre cells st →
    let d := run P ω pre x.size
    EraseBankState R B b s d cells st st.cache ∧
    BankPayloadView (sharedBankBase R B) B d (cells.update (b,k) (s.mem 10)) ∧ d.mem 6=s.mem 6 ∧
    ∀u≤x.size,(run P ω pre u).pc=e+u

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges

def eraseTestEntry (R B b e : ℕ) := e+(identify R B).size+(counterUpdate R b false).size+(payloadUpdate R B b).size+
  (RelocatableBankBlock.literal 8 (2*sharedBankBase R B)).size+(bankPageScanBlock B).length
def eraseKeepEntry (R B b e : ℕ) := eraseTestEntry R B b e+4
def eraseDropEntry (R B b e : ℕ) := eraseKeepEntry R B b e+(repair R B b (row R B)).size+1
def eraseJoin (R B b e : ℕ) := eraseDropEntry R B b e+(retire R B b).size

/-- The deletion entry debits the genuine populations, erases the physical
payload, recomputes its local minimum, and scans both parity keys for every
bank to decide whether to retire the whole page. It returns correct installed
code at both alternatives, including the skip jump and final cleanup. -/
def InstalledEraseEntrySpec : Prop :=
  ∀ (R B b e done w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let after := cells.update (b,k) (s.mem 10)
    let yes := retire R B b
    let no := repair R B b (row R B)
    let E := eraseKeepEntry R B b e
    let D := eraseDropEntry R B b e
    let J := eraseJoin R B b e
    0<w → b<B → s.pc=e → PackedCodeAt P e (code R B false b e done) → cells (b,k)≠0 → s.mem 10=0 →
    q∈st.pages ∧ PackedCodeAt P E (no.emit E) ∧ P[E+no.size]?=some (.jmp J) ∧
    PackedCodeAt P D (yes.emit D) ∧ PackedCodeAt P J ((finish R B done).emit J) ∧
    ∃ t : ℕ, e+t=E ∧
      let d := run P ω s t
      d.pc=(if bankPageOccupied B after q then E else D) ∧ EraseBankState R B b s d cells st st.cache ∧
      ∀u<t,(run P ω s u).pc=e+u

end DynBrooks.PhysicalBankChanges

namespace DynBrooks.PhysicalBankChanges
open RelocatableBankBlock
def retireTail (R B : ℕ) : RelocatableBankBlock := chain [
  simple [wordCopy (last R B) 30,.one 0,.sub 30 30 0],literal 14 2,
  simple [.udiv (parent R B) (last R B) 14],clearLastCaches R B,repairAll R B (parent R B),
  compact R B,simple [.sub 16 30 (row R B)],neg 16 (simple []) (repairAll R B (row R B))]
/-- An empty page is retired by shortening the tournament, compacting its
payload lanes and repeating the ancestor repair if the page moved. -/
def BankRetirementTailSpec : Prop :=
  ∀ (R B b e w : ℕ) (P : Program) (ω : ℕ → BitVec w) (s start : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem),
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let after := cells.update (b,k) (s.mem 10)
    let n := st.pages.length
    let i := st.pages.idxOf q+1
    let L := afterBankPages B cells st.pages b k (s.mem 10)
    let C := afterBankCache B cells st.pages st.cache b k (s.mem 10)
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let x := retireTail R B
    2≤w → b<B → q∈st.pages → bankPageOccupied B after q=false →
    EraseBankState R B b s start cells st (retireLocalCache st.pages after st.cache b i) →
    start.pc=e → PackedCodeAt P e (x.emit e) →
    ∃ t : ℕ, t≤x.size+2*B*(29*Nat.clog 2 (n+2)+2) ∧
      let d := run P ω start t
      d.pc=e+x.size ∧ d.mem 30=BitVec.ofNat w L.length ∧
      (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) ∧
      (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L after C j f) ∧
      (∀ a, 28≤a → a%2=0 → a≠30 → a≠last R B → a≠parent R B →
        (∀ j, 0<j → ∀ f,f<sharedBankStride B → a≠F j f) → d.mem a=start.mem a) ∧
      ∀ u<t,e≤(run P ω start u).pc ∧ (run P ω start u).pc<e+x.size
end DynBrooks.PhysicalBankChanges

namespace BankEraseProof.Accounting

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def silent : Instr → Bool
  | .read .. | .write .. | .coin .. => false
  | _ => true

private def Quiet (x : RelocatableBankBlock) : Prop := ∀ e, (x.emit e).all silent=true

private theorem quietSimple (X : Program) (h : X.all silent=true) : Quiet (RelocatableBankBlock.simple X) := fun _ => h

private theorem quietSequence {x y : RelocatableBankBlock} (a : Quiet x) (b : Quiet y) : Quiet (x.seq y) := by
  intro e; simp only [RelocatableBankBlock.seq,List.all_append,a e,b (e+x.size),Bool.and_self]

private theorem quietChain (xs : List RelocatableBankBlock) (h : ∀ x∈xs, Quiet x) : Quiet (RelocatableBankBlock.chain xs) := by
  induction xs with
  | nil => exact quietSimple [] rfl
  | cons x xs ih => exact quietSequence (h _ (by simp)) (ih (by intro a ha; exact h _ (by simp [ha])))

private theorem quietNegative (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.neg r yes no) := by
  intro e; simp [RelocatableBankBlock.neg,silent,a _,b _]

private theorem quietZero (r : ℕ) {yes no : RelocatableBankBlock} (a : Quiet yes) (b : Quiet no) : Quiet (RelocatableBankBlock.zero r yes no) :=
  quietSequence (quietSimple _ rfl) (quietNegative _ a b)

private theorem quietAll (B : ℕ) (f : ℕ → RelocatableBankBlock) (h : ∀ b, Quiet (f b)) : Quiet (RelocatableBankBlock.allBanks B f) := by
  apply quietChain; intro x hx; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; exact h b

private theorem digitsSilent (r n : ℕ) : (packedLiteralDigits r n).all silent=true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]; split
    · rfl
    · rw [List.all_append,ih (n/2) (by omega)]
      split <;> rfl

private theorem quietLiteral (r n : ℕ) : Quiet (RelocatableBankBlock.literal r n) := by
  apply quietSimple
  simp [packedLiteral,silent,digitsSilent]

private theorem quietRepairLoop : Quiet RelocatableBankBlock.repairLoop := fun _ => rfl
private theorem scanSilent (B : ℕ) : (bankPageScanBlock B).all silent=true := by
  have loop (n : ℕ) : (bankPageScanRows n).all silent=true := by
    induction n with | zero => rfl | succ n ih => simp only [bankPageScanRows,List.all_append,ih]; rfl
  simp only [bankPageScanBlock,List.all_append,loop]; rfl
private theorem moveSilent (m : ℕ) : (relocatePageBlock m).all silent=true := by
  induction m with | zero => rfl | succ n ih => simp only [relocatePageBlock,List.all_append,ih]; rfl

private theorem guardQuiet (R B : ℕ) : Quiet (PhysicalBankChanges.guard R B) := by
  unfold PhysicalBankChanges.guard; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietNegative 4 (quietSimple _ rfl) (quietSimple _ rfl), by simp⟩

private theorem idQuiet (R B : ℕ) : Quiet (identify R B) := by
  unfold identify; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, by simp⟩

private theorem counterQuiet (R b : ℕ) (d : Bool) : Quiet (counterUpdate R b d) := by cases d <;> exact quietSimple _ rfl

private theorem payloadQuiet (R B b : ℕ) : Quiet (payloadUpdate R B b) := by
  unfold payloadUpdate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietSimple _ rfl, by simp⟩

private theorem repairQuiet (R B b row : ℕ) : Quiet (repair R B b row) := by
  unfold repair; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietLiteral _ _, quietSimple _ rfl, quietRepairLoop, by simp⟩

private theorem allRepairQuiet (R B row : ℕ) : Quiet (repairAll R B row) := quietAll _ _ (fun b => repairQuiet R B b row)

private theorem allocQuiet (R B : ℕ) : Quiet (allocate R B) := by
  unfold allocate; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem clearQuiet (R B : ℕ) : Quiet (clearLastCaches R B) := by
  unfold clearLastCaches; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietAll _ _ (fun _ => quietSimple _ rfl), by simp⟩

private theorem compactQuiet (R B : ℕ) : Quiet (compact R B) := by
  unfold compact; apply quietChain; simp only [List.forall_mem_cons]
  exact ⟨quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietLiteral _ _, quietSimple _ rfl, quietSimple _ (moveSilent _), by simp⟩

private theorem retireQuiet (R B b : ℕ) : Quiet (retire R B b) := by
  have c := clearQuiet R B; have p := repairQuiet R B b (row R B); have compact := compactQuiet R B
  have pa := allRepairQuiet R B (parent R B); have ro := allRepairQuiet R B (row R B)
  unfold retire; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨p,quietSimple _ rfl,quietLiteral _ _,quietSimple _ rfl,c,pa,compact,quietSimple _ rfl,
    quietNegative _ (quietSimple _ rfl) ro,by simp⟩

private theorem insertQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.insert R B b) := by
  have g := guardQuiet R B; have i := idQuiet R B; have c := counterQuiet R b true; have a := allocQuiet R B
  have p := payloadQuiet R B b; have all := allRepairQuiet R B (row R B); have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.insert; apply quietChain
  simp only [List.forall_mem_cons]
  refine ⟨g,i,c,quietZero _ ?_ (quietSequence p r),by simp⟩
  apply quietChain; simp only [List.forall_mem_cons]; exact ⟨a,p,all,by simp⟩

private theorem eraseQuiet (R B b : ℕ) : Quiet (PhysicalBankChanges.erase R B b) := by
  have i := idQuiet R B; have c := counterQuiet R b false; have p := payloadQuiet R B b
  have a := retireQuiet R B b; have r := repairQuiet R B b (row R B)
  unfold PhysicalBankChanges.erase; apply quietChain
  simp only [List.forall_mem_cons]
  exact ⟨i,c,p,quietLiteral _ _,quietSimple _ (scanSilent B),quietZero _ a r,by simp⟩

private theorem codeSilent (R B : ℕ) (d : Bool) (b e done : ℕ) : (code R B d b e done).all silent=true := by
  have last : Quiet (finish R B done) := quietSimple _ rfl
  cases d
  · exact quietSequence (eraseQuiet R B b) last e
  · exact quietSequence (insertQuiet R B b) last e

private theorem used_assign {w} (s : Config w) (i : ℕ) (v : BitVec w) : usedCells (s.assign i v) ≤ usedCells s+1 := by
  let S := {j : ℕ | s.mem j ≠ 0}
  have sub : {j : ℕ | (s.assign i v).mem j ≠ 0} ⊆ insert i S := by
    intro j hj; by_cases h : j=i
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hj)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private theorem clockStep {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (op : Instr)
    (ip : P[s.pc]?=some op) (h : silent op=true) :
    let d := step P ω s
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+1 := by
  cases op <;> simp only [silent] at h <;> try contradiction
  all_goals simp only [step,ip]
  all_goals first
    | exact ⟨rfl,rfl,rfl,used_assign _ _ _⟩
    | exact ⟨True.intro,True.intro,True.intro,by change usedCells s≤usedCells s+1; simp⟩
    | split <;> exact ⟨rfl,rfl,rfl,by change usedCells s≤usedCells s+1; simp⟩

private theorem trace {w} (P L : Program) (e t : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (code : PackedCodeAt P e L) (free : L.all silent=true)
    (range : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+L.length) :
    (∀u<t,¬IsCompleted P (run P ω s u)) ∧ ∀ u≤t, let d := run P ω s u
      d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧ usedCells d≤usedCells s+(u:ℕ∞) := by
  have atOp (u : ℕ) (hu : u<t) : ∃ op, P[(run P ω s u).pc]?=some op ∧ silent op=true := by
    obtain ⟨lo,hi⟩ := range u hu
    let i := (run P ω s u).pc-e
    have bound : i<L.length := by dsimp [i]; omega
    have jump : (run P ω s u).pc=e+i := by dsimp [i]; omega
    refine ⟨L[i],?_,List.all_eq_true.mp free _ (List.getElem_mem bound)⟩
    rw [jump,code i bound,List.getElem?_eq_getElem bound]
  constructor
  · intro u hu; obtain ⟨op,ip,ok⟩ := atOp u hu
    rintro ⟨⟨a,lookup⟩,_⟩; rw [ip] at lookup
    obtain rfl := Option.some.inj lookup
    cases ok
  · intro u
    induction u with
    | zero => intro _; exact ⟨rfl,rfl,rfl,by simp [run]⟩
    | succ u ih =>
      intro limit
      obtain ⟨ip,op,co,sp⟩ := ih (by omega)
      obtain ⟨ins,l,q⟩ := atOp u (by omega)
      obtain ⟨jump,out,coins,delta⟩ := clockStep P ω (run P ω s u) ins l q
      rw [show run P ω s (u+1)=step P ω (run P ω s u) from Function.iterate_succ_apply' _ _ _]
      refine ⟨jump.trans ip,out.trans op,coins.trans co,?_⟩
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using delta.trans (add_le_add sp (le_refl (1:ℕ∞)))

private theorem spaceLift {x y : ℕ∞} {a : ℝ} (t : ℕ) (h : LeReal x a) (le : y≤x+t) : LeReal y (a+t) := by
  obtain ⟨n,hn,na⟩ := h
  have yn : y≤((n+t:ℕ):ℕ∞) := by simpa only [hn,Nat.cast_add] using le
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) yn
  have cmp : y≤n+t := by exact_mod_cast yn
  have real : (y:ℝ)≤(n:ℝ)+t := by exact_mod_cast cmp
  exact ⟨y,rfl,by linarith⟩

private theorem leReal_mono {x : ℕ∞} {a b : ℝ} (h : LeReal x a) (le : a≤b) : LeReal x b := by
  obtain ⟨n,eq,lt⟩ := h; exact ⟨n,eq,lt.trans le⟩

private def arena (R B : ℕ) : ℝ := ((sharedBankBase R B+sharedBankStride B+1 : ℕ):ℝ)
private theorem constantBounds (R B : ℕ) : arena R B+2*timeFactor R B≤factor R B := by
  let x := span R B+sharedBankBase R B+sharedBankStride B+10
  have term : (B+1)*(span R B+1)≤(B+1)*x := Nat.mul_le_mul_left _ (by dsimp [x]; omega)
  have area : sharedBankBase R B+sharedBankStride B+1≤(B+1)*x := by
    have lt : sharedBankBase R B+sharedBankStride B+1≤x := by dsimp [x]; omega
    exact lt.trans (Nat.le_mul_of_pos_left x (by omega))
  unfold arena timeFactor factor
  push_cast
  have nm : sharedBankBase R B+sharedBankStride B+1 + 2*(10*(B+1)*(span R B+1))≤100*(B+1)*x := by
    rw [Nat.mul_assoc 10, Nat.mul_assoc 100]; omega
  exact_mod_cast nm

private theorem release {R B w} (storage : SharedBankStorageSpec) (dir : Bool) (b e done : ℕ) (P : Program) (ω : ℕ → BitVec w)
    (s : Config w) (cells after : (ℕ × ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (codeAt : PackedCodeAt P e (code R B dir b e done)) (t : ℕ) (ht : 0<t) (pc : (run P ω s t).pc=done)
    (finish : Nonempty (SharedBankStorage R B w after (run P ω s t).mem))
    (reg : ∀i<R,(run P ω s t).mem (packedCoreReg i)=s.mem (packedCoreReg i))
    (ranges : ∀u<t,e≤(run P ω s u).pc ∧ (run P ω s u).pc<e+(code R B dir b e done).length)
    (cost : (t:ℝ)≤timeFactor R B*((Nat.clog 2 (max cells.support.card after.support.card+2):ℝ)+1)) :
    bankWriteResult R B (factor R B) P ω s done cells after := by
  let m := max cells.support.card after.support.card
  let log := Nat.clog 2 (m+2)
  let A := arena R B; let H := timeFactor R B; let F := factor R B
  have hA : 0≤A := by dsimp [A,arena]; positivity
  have hH : 0≤H := by dsimp [H,timeFactor]; positivity
  have bound : A+2*H≤F := constantBounds _ _
  have stateBound : LeReal (usedCells s) (A*(1+cells.support.card)) := (storage.2.2 R B w ⟨s,cells⟩ s st).2.1
  have linLog : log ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m+1))
  have logReal : (log:ℝ)+1≤2*(1+(m:ℝ)) := by
    have h : (log:ℝ)≤(m:ℝ)+1 := by exact_mod_cast linLog
    have := Nat.cast_nonneg (α:=ℝ) m; linarith
  have cost' : (t:ℝ) ≤ H*((log:ℝ)+1) := cost
  obtain ⟨safe,all⟩ := trace P _ e t ω s codeAt (codeSilent _ _ _ _ _ _) ranges
  obtain ⟨input,out,coins,_⟩ := all t le_rfl
  refine Or.inr ⟨t,ht,pc,finish,reg,input,out,coins,safe,?_⟩
  intro _
  constructor
  · change (t:ℝ)≤F*((log:ℝ)+1)^2
    have lp := Nat.cast_nonneg (α:=ℝ) log
    have lc : (log:ℝ)+1≤((log:ℝ)+1)^2 := by nlinarith [sq_nonneg (log:ℝ)]
    exact cost'.trans (mul_le_mul (by linarith) lc (by positivity) (by linarith))
  · intro u hu
    obtain ⟨_,_,_,sup⟩ := all u hu
    apply leReal_mono (spaceLift u stateBound sup)
    have us : (u:ℝ)≤t := by exact_mod_cast hu
    have zc : (cells.support.card:ℝ) ≤ m := by exact_mod_cast le_max_left cells.support.card after.support.card
    change A*(1+cells.support.card)+u≤F*(1+(m:ℝ))
    calc
      _ ≤ A*(1+(m:ℝ)) + H*(2*(1+(m:ℝ))) := add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA)
        (us.trans (cost'.trans (mul_le_mul_of_nonneg_left logReal hH)))
      _ = (A+2*H)*(1+(m:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)

theorem result (hguard : InstalledBankGuardSpec) (hstorage : SharedBankStorageSpec)
    (R B : ℕ) (grow : Bool) (cert : Successful R B grow) : Executes R B grow := by
  intro b hb P e done w ω s cells hw pc st link lane
  dsimp only; intro val mode
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let newCells := cells.update (b,k) v
  by_cases cap : bankFits (sharedBankGuard R B) w newCells.support.card
  · obtain ⟨t,pos,endPC,final,regs,safe,cost⟩ := cert b hb P e done w ω s cells hw pc st link lane val mode cap
    exact release hstorage grow b e done P ω s cells _ st link t pos endPC final regs safe cost
  · cases grow
    · have value : v=0 := mode.2
      have card : newCells.support.card≤cells.support.card := by
        change (cells.update (b,k) v).support.card≤cells.support.card
        rw [value,Finsupp.support_update_zero]; exact Finset.card_le_card (Finset.erase_subset _ _)
      have was := st.capacity
      unfold bankFits at was cap
      have le := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show newCells.support.card+1≤cells.support.card+1 by omega)
      omega
    · exact (hguard.2 R B b e done w P ω s cells st hw pc link mode.1 mode.2 cap).2

end BankEraseProof.Accounting

namespace BankEraseProof.Guard

open DynBrooks DynApproxIdx.Main

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha

private theorem simpleReadNever {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w)
    (c : Config w) (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X)
    (t : ℕ) (ht : t<X.length) : ¬ IsCompleted P (run P ω c t) := by
  rintro ⟨⟨a,hr⟩,_⟩
  rw [(straight ω c link hpc h _ (by omega)).1,link _ ht,List.getElem?_eq_getElem ht] at hr
  have hh : X[t] = .read a := Option.some.inj hr
  obtain ⟨d,_,he⟩ := h X[t] (List.getElem_mem ht)
  rw [hh] at he
  cases he

private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
open Classical in
private theorem fits_msb {w E z : ℕ} (hw : 0<w) (h : bankFits E w z) :
    (BitVec.ofNat w (E+(E+1)*(z+2))).msb = decide (¬bankFits E w (z+1)) := by
  have two : 2^w=2^(w-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  have eq : E+(E+1)*(z+2) = (E+(E+1)*(z+1))+(E+1) := by ring
  have extra : E+1≤E+(E+1)*(z+1) := by nlinarith
  unfold bankFits at h ⊢
  have fit : E+(E+1)*(z+2)<2^w := by omega
  simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  congr 1
  simp [Nat.add_assoc]

private def testSize : Program := [.one 0,.add 2 28 0,.add 4 2 0,.add 8 12 0,.mul 4 4 8,.add 4 4 12]
private def branchSize (atPC : ℕ) : Program := [.bltz 4 (atPC+2),.jmp (atPC+3),.halt]

private theorem guardShape (R B e : ℕ) :
    let X := packedLiteral 12 (sharedBankGuard R B)
    (PhysicalBankChanges.guard R B).emit e = X++(testSize++branchSize (e+X.length+6)) := by rfl

private theorem sizeFormula (R B : ℕ) : (PhysicalBankChanges.guard R B).size=(packedLiteral 12 (sharedBankGuard R B)).length+9 := rfl

private def work : Finset ℕ := {0,2,4,8,12}
private theorem testWrites : Writes work testSize := by repeat first | exact writesZero | apply writesCons rfl (by simp [work])

private structure Quiet {w} (s d : Config w) : Prop where
  frame : ∀ a∉work,d.mem a=s.mem a
  input : d.input=s.input
  output : d.output=s.output
  coins : d.coinPos=s.coinPos

private theorem Quiet.jump {w} {s d : Config w} (q : Quiet s d) (pc : ℕ) : Quiet s {d with pc:=pc} :=
  ⟨q.frame,q.input,q.output,q.coins⟩

private theorem Quiet.raw {w} {s d : Config w} (q : Quiet s d) :
    d.input=s.input ∧ d.output=s.output ∧ d.coinPos=s.coinPos ∧
    (∀ a, a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → d.mem a=s.mem a) ∧ usedCells d≤usedCells s+5 := by
  refine ⟨q.input,q.output,q.coins,fun a h0 h2 h4 h8 h12 => q.frame a (by simp [work,h0,h2,h4,h8,h12]),?_⟩
  let A := {i : ℕ | s.mem i≠0}
  have sub : {i : ℕ | d.mem i≠0} ⊆ A ∪ (work : Set ℕ) := by
    intro i hi; by_cases h : i∈work
    · exact Or.inr h
    · exact Or.inl (by simpa only [A,Set.mem_ofPred_eq,q.frame _ h] using hi)
  have card : work.card=5 := by decide
  simpa only [usedCells,A,Set.encard_coe_eq_coe_finsetCard,card,Nat.cast_ofNat] using (Set.encard_mono sub).trans (Set.encard_union_le A work)

private theorem compute {w} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (e E z : ℕ)
    (link : PackedCodeAt P e testSize) (pc : s.pc=e) (he : s.mem 12=BitVec.ofNat w E) (hz : s.mem 28=BitVec.ofNat w z) :
    (run P ω s 6).mem 4=BitVec.ofNat w (E+(E+1)*(z+2)) := by
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 (BitVec.ofNat w (z+1))
  let s3 := s2.assign 4 (BitVec.ofNat w (z+2))
  let s4 := s3.assign 8 (BitVec.ofNat w (E+1))
  let s5 := s4.assign 4 (BitVec.ofNat w ((z+2)*(E+1)))
  let s6 := s5.assign 4 (BitVec.ofNat w ((z+2)*(E+1)+E))
  have i0 : P[e]?=some (.one 0) := by simpa [testSize] using link 0 (by decide)
  have i1 : P[e+1]?=some (.add 2 28 0) := by simpa [testSize] using link 1 (by decide)
  have i2 : P[e+2]?=some (.add 4 2 0) := by simpa [testSize] using link 2 (by decide)
  have i3 : P[e+3]?=some (.add 8 12 0) := by simpa [testSize] using link 3 (by decide)
  have i4 : P[e+4]?=some (.mul 4 4 8) := by simpa [testSize] using link 4 (by decide)
  have i5 : P[e+5]?=some (.add 4 4 12) := by simpa [testSize] using link 5 (by decide)
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,i0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]
    have hpc : s1.pc=e+1 := r1 ▸ (straight ω s link pc testWrites 1 (by decide)).1
    simp only [step,hpc,i1]
    simp [s2,s1,Config.assign,hz,BitVec.ofNat_add_ofNat]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]
    have hpc : s2.pc=e+2 := r2 ▸ (straight ω s link pc testWrites 2 (by decide)).1
    simp only [step,hpc,i2]
    simp [s3,s2,s1,Config.assign,BitVec.ofNat_add_ofNat]
  have r4 : run P ω s 4=s4 := by
    rw [next s 3,r3]
    have hpc : s3.pc=e+3 := r3 ▸ (straight ω s link pc testWrites 3 (by decide)).1
    simp only [step,hpc,i3]
    simp [s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  have r5 : run P ω s 5=s5 := by
    rw [next s 4,r4]
    have hpc : s4.pc=e+4 := r4 ▸ (straight ω s link pc testWrites 4 (by decide)).1
    simp only [step,hpc,i4]
    simp [s5,s4,s3,s2,s1,Config.assign,BitVec.ofNat_mul_ofNat]
  have r6 : run P ω s 6=s6 := by
    rw [next s 5,r5]
    have hpc : s5.pc=e+5 := r5 ▸ (straight ω s link pc testWrites 5 (by decide)).1
    simp only [step,hpc,i5]
    simp [s6,s5,s4,s3,s2,s1,Config.assign,he,BitVec.ofNat_add_ofNat]
  rw [r6]; simp only [s6,Config.assign,Function.update_self]; congr 1; ring

open Classical in
private theorem guardOK (P : Program) (e R B : ℕ) (link : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e))
    (w z : ℕ) (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (pc : s.pc=e) (hz : s.mem 28=BitVec.ofNat w z)
    (old : bankFits (sharedBankGuard R B) w z) :
    let good := bankFits (sharedBankGuard R B) w (z+1)
    let l := (packedLiteral 12 (sharedBankGuard R B)).length
    let t := l+(if good then 8 else 7)
    (∀ i<t, ¬IsCompleted P (run P ω s i)) ∧ (∀ i≤t,Quiet s (run P ω s i)) ∧
    (if good then (run P ω s t).pc=e+(PhysicalBankChanges.guard R B).size
     else P[(run P ω s t).pc]?=some .halt ∧ (∀ j, run P ω s (t+j)=run P ω s t) ∧
       ∀ j, ¬IsCompleted P (run P ω s j)) := by
  classical
  let E := sharedBankGuard R B
  let X := packedLiteral 12 E
  let l := X.length
  let n := l+6
  let atPC := e+n
  let middle := run P ω s l
  let d := run P ω s n
  have split : PackedCodeAt P e (X++(testSize++branchSize atPC)) := by
    rw [guardShape] at link
    simpa only [X,E,l,n,atPC,Nat.add_assoc] using link
  have both : PackedCodeAt P e ((X++testSize)++branchSize atPC) := by simpa only [List.append_assoc] using split
  have lin := leftCode both
  have length : (X++testSize).length=n := by simp [testSize,n,l]
  have wX : Writes work X := writesLarger (literalWrites 12 E) (by intro a ha; simp only [work,Finset.mem_insert,Finset.mem_singleton] at ha ⊢; tauto)
  have wf := writesAdd wX testWrites
  have stay (i : ℕ) (hi : i≤n) : Quiet s (run P ω s i) := by
    obtain ⟨_,h,a,b,c⟩ := straight ω s lin pc wf i (by rwa [length])
    exact ⟨h,a,b,c⟩
  have safe (i : ℕ) (hi : i<n) : ¬IsCompleted P (run P ω s i) := simpleReadNever ω s lin pc wf i (by rwa [length])
  have mid := straight ω s (leftCode split) pc wX l le_rfl
  have vE : middle.mem 12=BitVec.ofNat w E := literalWord P ω 12 E (by decide) s (leftCode split) pc
  have vz : middle.mem 28=BitVec.ofNat w z := (mid.2.1 28 (by simp [work])).trans hz
  have v4 := compute P ω middle (e+l) E z (leftCode (rightCode split)) mid.1 vE vz
  have expand : d=run P ω middle 6 := forward s l 6
  have sign : (d.mem 4).msb=decide (¬bankFits E w (z+1)) := by rw [expand,v4]; exact fits_msb hw old
  have atD : d.pc=atPC := (straight ω s lin pc wf n (by rw [length])).1
  have tail : PackedCodeAt P atPC (branchSize atPC) := by simpa only [length,atPC] using rightCode both
  have b0 : P[atPC]?=some (.bltz 4 (atPC+2)) := by simpa [branchSize] using tail 0 (by change 0<3; decide)
  have b1 : P[atPC+1]?=some (.jmp (atPC+3)) := by simpa [branchSize] using tail 1 (by change 1<3; decide)
  have b2 : P[atPC+2]?=some .halt := by simpa [branchSize] using tail 2 (by change 2<3; decide)
  have notD : ¬IsCompleted P d := by rintro ⟨⟨a,lookup⟩,_⟩; rw [atD,b0] at lookup; cases lookup
  have qD : Quiet s d := stay n le_rfl
  by_cases good : bankFits E w (z+1)
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_pos g,if_pos good]
    have sg : (d.mem 4).msb=false := by rw [sign,decide_eq_false_iff_not]; exact not_not_intro good
    let d1 := {d with pc:=atPC+1}
    let d2 := {d1 with pc:=atPC+3}
    have r1 : run P ω s (n+1)=d1 := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,Bool.false_eq_true,if_false,d1]
    have r2 : run P ω s (n+2)=d2 := by rw [next s (n+1),r1]; simp only [step,show d1.pc=atPC+1 from rfl,b1,d2]
    have endAt : l+8=n+2 := rfl
    refine ⟨?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · rcases (by omega : i=n ∨ i=n+1) with rfl|rfl
        · exact notD
        · rw [r1]; rintro ⟨⟨a,lookup⟩,_⟩; change P[atPC+1]?=_ at lookup; rw [b1] at lookup; cases lookup
    · intro i hi; change i≤l+8 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · rcases (by omega : i=n+1 ∨ i=n+2) with rfl|rfl
        · rw [r1]; exact qD.jump _
        · rw [r2]; exact (qD.jump _).jump _
    · change (run P ω s (l+8)).pc=_
      rw [endAt,r2,sizeFormula]; change atPC+3=e+(l+9); dsimp [atPC,n]; omega
  · change (∀ i<l+if bankFits E w (z+1) then 8 else 7, _) ∧ _
    have g : ¬bankFits (sharedBankGuard R B) w (z+1) := good
    simp only [if_neg g,if_neg good]
    have sg : (d.mem 4).msb=true := by rw [sign,decide_eq_true_eq]; exact good
    let y := {d with pc:=atPC+2}
    have r1 : run P ω s (n+1)=y := by rw [next]; change step P ω d=_; simp only [step,atD,b0,sg,if_true,y]
    have endAt : l+7=n+1 := rfl
    have stopped : P[y.pc]?=some .halt := b2
    have stableStep : step P ω y=y := by simp [step,stopped]
    have stable (j : ℕ) : run P ω y j=y := by induction j with | zero => rfl | succ j ih => rw [next,ih,stableStep]
    have clear : ¬IsCompleted P y := by rintro ⟨⟨a,lookup⟩,_⟩; rw [stopped] at lookup; cases lookup
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi; by_cases earlier : i<n
      · exact safe _ earlier
      · have : i=n := by omega
        subst i; exact notD
    · intro i hi; change i≤l+7 at hi; by_cases earlier : i≤n
      · exact stay _ earlier
      · have : i=n+1 := by omega
        subst i; rw [r1]; exact qD.jump _
    · change P[(run P ω s (l+7)).pc]?=_; rw [endAt,r1]; exact stopped
    · intro j; change run P ω s (l+7+j)=run P ω s (l+7)
      rw [endAt,forward s (n+1) j,r1,stable]
    · intro i; by_cases earlier : i<n
      · exact safe _ earlier
      · by_cases eq : i=n
        · subst i; exact notD
        · have eqn : i=(n+1)+(i-(n+1)) := by omega
          rw [eqn,forward s (n+1),r1,stable]; exact clear

theorem result : InstalledBankGuardSpec := by
  classical
  refine ⟨?_,?_⟩
  · intro P e R B code w z ω s hw pc hz old
    obtain ⟨safe,frame,finish⟩ := guardOK P e R B code w z ω s hw pc hz old
    exact ⟨safe,fun i hi => (frame i hi).raw,finish⟩
  · intro R B b e done w P ω s cells st hw pc link
    dsimp only; intro empty nz exhausted
    let k := (s.mem 6).toNat
    let u := s.mem 10
    have orig : (b,k)∉cells.support := fun h => (Finsupp.mem_support_iff.mp h) empty
    have plus : (cells.update (b,k) u).support.card=cells.support.card+1 := by rw [Finsupp.support_update_ne_zero cells (b,k) nz,Finset.card_insert_of_notMem orig]
    have guard : PackedCodeAt P e ((PhysicalBankChanges.guard R B).emit e) := by
      let rest := (RelocatableBankBlock.chain [PhysicalBankChanges.identify R B,PhysicalBankChanges.counterUpdate R b true,
        RelocatableBankBlock.zero (PhysicalBankChanges.row R B) (RelocatableBankBlock.chain [PhysicalBankChanges.allocate R B,
          PhysicalBankChanges.payloadUpdate R B b,PhysicalBankChanges.repairAll R B (PhysicalBankChanges.row R B)])
          (RelocatableBankBlock.seq (PhysicalBankChanges.payloadUpdate R B b) (PhysicalBankChanges.repair R B b (PhysicalBankChanges.row R B)))])
      have all : PackedCodeAt P e ((PhysicalBankChanges.insert R B b).emit e ++ (PhysicalBankChanges.finish R B done).emit (e+(PhysicalBankChanges.insert R B b).size)) := link
      have first : PackedCodeAt P e (((PhysicalBankChanges.guard R B).emit e) ++ rest.emit (e+(PhysicalBankChanges.guard R B).size)) := leftCode all
      exact leftCode first
    have bad : ¬bankFits (sharedBankGuard R B) w (cells.support.card+1) := plus ▸ exhausted
    have h := (guardOK P e R B guard w cells.support.card ω s (by omega) pc st.sizeWord st.capacity).2.2
    simp only [if_neg bad] at h
    refine ⟨h.2.2,Or.inl ⟨h.2.2,?_⟩⟩
    rintro ⟨_,cap⟩; exact exhausted cap

end BankEraseProof.Guard

namespace BankEraseProof.Metadata

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private def selectA (R B : ℕ) : Program := [.one 0,.bor (bucket R B) 6 0,.load 18 (bucket R B)]
private def selectB (R B : ℕ) : Program := [.udiv (row R B) 18 14]
private theorem idShape (R B e : ℕ) : (identify R B).emit e=selectA R B++(packedLiteral 14 (2*sharedBankStride B)++selectB R B) := by
  simp [identify,selectA,selectB,RelocatableBankBlock.chain,RelocatableBankBlock.seq,RelocatableBankBlock.literal,RelocatableBankBlock.simple]
private theorem idSize (R B : ℕ) : (identify R B).size=3+(packedLiteral 14 (2*sharedBankStride B)).length+1 := by
  simpa only [idShape,List.length_append,show (selectA R B).length=3 from rfl,show (selectB R B).length=1 from rfl,Nat.add_assoc] using ((identify R B).length 0).symm

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem idExec {w} (R B e : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w) (pages : List ℕ)
    (hw : 0<w) (pc : s.pc=e) (link : PackedCodeAt P e ((identify R B).emit e))
    (fit : bankFits (sharedBankGuard R B) w pages.length) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    (s.mem q).toNat=2*sharedBankStride B*pageNumber pages q →
    let d := run P ω s (identify R B).size
    (d.mem (bucket R B)).toNat=q ∧ (d.mem (row R B)).toNat=pageNumber pages q ∧
    (∀ a, a≠0 → a≠14 → a≠18 → a≠row R B → a≠bucket R B → d.mem a=s.mem a) ∧
    ∀ u ≤ (identify R B).size, (run P ω s u).pc=e+u := by
  dsimp only; intro dir
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let Q := s.mem 6 ||| (1 : BitVec w)
  let a := bucket R B
  let r := row R B
  let h := 2*sharedBankStride B
  let L := packedLiteral 14 h
  have ab : 32 ≤ a := by dsimp [a,bucket,packedPageField,sharedBankBase]; omega
  have rb : 32 ≤ r := by dsimp [r,row,packedPageField,sharedBankBase]; omega
  have dist : a≠r := by dsimp [a,r,row,bucket,packedPageField]; omega
  have ae : a%2=0 := by simp [a,bucket,packedPageField]
  have qo : q%2=1 := slot_odd k
  have qword : Q.toNat=q := by simp [Q,q,k,directorySlot,BitVec.toNat_one hw]
  have bodies : PackedCodeAt P e (selectA R B++(L++selectB R B)) := idShape R B e ▸ link
  have p := leftCode bodies
  have rest : PackedCodeAt P (e+3) (L++selectB R B) := rightCode bodies
  have p0 : P[e]?=some (.one 0) := by simpa [selectA] using p 0 (by simp [selectA])
  have p1 : P[e+1]?=some (.bor a 6 0) := by simpa [selectA,a] using p 1 (by simp [selectA])
  have p2 : P[e+2]?=some (.load 18 a) := by simpa [selectA,a] using p 2 (by simp [selectA])
  let s1 := s.assign 0 1
  let s2 := s1.assign a Q
  let s3 := s2.assign 18 (s.mem q)
  have run1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,p0,s1]
  have one : s1.mem 0=1 := by simp [s1,Config.assign]
  have key : s1.mem 6=s.mem 6 := by simp [s1,Config.assign]
  have pc1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have pc2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have run2 : run P ω s 2=s2 := by rw [next s 1,run1]; simp only [step,pc1,p1,one,key]; rfl
  have slot : s2.mem a=Q := by simp [s2,Config.assign]
  have old : s2.mem q=s.mem q := by
    simp [s2,s1,Config.assign,Function.update_of_ne (by omega : q≠a),Function.update_of_ne (by omega : q≠0)]
  have run3 : run P ω s 3=s3 := by rw [next s 2,run2]; simp only [step,pc2,p2,slot,qword,old]; rfl
  have pc3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have ptr : s3.mem 18=s.mem q := by simp [s3,Config.assign]
  have bucket3 : s3.mem a=Q := by simpa [s3,Config.assign,Function.update_of_ne (by omega : a≠18)] using slot
  let d := run P ω s3 L.length
  have t := straight ω s3 (leftCode rest) pc3 (literalWrites 14 h) L.length le_rfl
  have info : d.mem 14=BitVec.ofNat w h := literalWord P ω 14 h (by decide) s3 (leftCode rest) pc3
  have wa : d.mem a=Q := (t.2.1 a (by simp [show a≠0 by omega,show a≠14 by omega])).trans bucket3
  have wp : d.mem 18=s.mem q := (t.2.1 18 (by decide)).trans ptr
  have stepPC : d.pc=e+3+L.length := t.1
  have op : P[d.pc]?=some (.udiv r 18 14) := by rw [stepPC]; simpa [selectB,r] using rightCode rest 0 (by simp [selectB])
  have positive : 0<h := by dsimp [h,sharedBankStride]; omega
  have room' := room fit
  have pow : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hFit : h<2^w := by dsimp [h]; nlinarith only [room',pow]
  have divWord : ((s.mem q)/(BitVec.ofNat w h)).toNat=pageNumber pages q := by
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hFit,dir]
    exact Nat.mul_div_cancel_left _ positive
  let endS := d.assign r ((s.mem q)/(BitVec.ofNat w h))
  have final : run P ω s (identify R B).size=endS := by
    rw [idSize,forward,forward,run3]; change step P ω d=_
    simp only [step,op,wp,info,endS,BitVec.udiv_eq]
  rw [final]
  let S : Finset ℕ := {0,14,18,r,a}
  have writes : Writes S (selectA R B++(L++selectB R B)) := by
    apply writesAdd
    · repeat first | exact writesZero | apply writesCons rfl (by simp [S,a])
    · apply writesAdd (writesLarger (literalWrites 14 h) ?_)
      · repeat first | exact writesZero | apply writesCons rfl (by simp [S,r])
      · intro j hj; simpa [S] using (show j=0 ∨ j=14 from by simpa using hj).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
  have len : (selectA R B++(L++selectB R B)).length=(identify R B).size := by
    rw [← idShape R B 0]; exact (identify R B).length 0
  refine ⟨?_,?_,?_,?_⟩
  · have x : endS.mem a=d.mem a := by simp [endS,Config.assign,dist]
    rw [x,wa,qword]
  · change (endS.mem r).toNat=pageNumber pages q
    simpa only [endS,Config.assign,Function.update_self] using divWord
  · intro j j0 j14 j18 jr ja
    change j≠r at jr; change j≠a at ja
    have f := (straight ω s bodies pc writes (identify R B).size (le_of_eq len.symm)).2.1 j
      (by simp [S,j0,j14,j18,jr,ja])
    exact final ▸ f
  · intro u hu; exact (straight ω s bodies pc writes u (hu.trans (le_of_eq len.symm))).1

private def countInstr (grow : Bool) (a : ℕ) : Instr := if grow then .add a a 0 else .sub a a 0
private def countWord {w : ℕ} (grow : Bool) (v : BitVec w) : BitVec w := if grow then v+1 else v-1

private theorem nextCount {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a : ℕ) (g : Bool)
    (ip : P[s.pc]?=some (countInstr g a)) (one : s.mem 0=1) :
    step P ω s=s.assign a (countWord g (s.mem a)) := by
  cases g <;> simp only [step,ip,countInstr,countWord,Bool.false_eq_true,if_false,if_true,one]

private theorem countsExec {w} (R b e : ℕ) (g : Bool) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((counterUpdate R b g).emit e)) :
    let a := packedCountReg R b
    let x := counterUpdate R b g
    let d := run P ω s x.size
    d.mem 28=countWord g (s.mem 28) ∧ d.mem a=countWord g (s.mem a) ∧
    (∀ j, j≠0 → j≠28 → j≠a → d.mem j=s.mem j) ∧ ∀ u ≤ x.size, (run P ω s u).pc=e+u := by
  let a := packedCountReg R b
  let X : Program := [.one 0,countInstr g 28,countInstr g a]
  have high : 32 ≤ a := by dsimp [a,packedCountReg,packedCoreReg]; omega
  have shape : (counterUpdate R b g).emit e=X := by cases g <;> rfl
  have len : (counterUpdate R b g).size=3 := by cases g <;> rfl
  have has := shape ▸ link
  have op0 : P[e]?=some (.one 0) := by simpa [X] using has 0 (by simp [X])
  have op1 : P[e+1]?=some (countInstr g 28) := by simpa [X] using has 1 (by simp [X])
  have op2 : P[e+2]?=some (countInstr g a) := by simpa [X] using has 2 (by simp [X])
  let s1 := s.assign 0 1
  let s2 := s1.assign 28 (countWord g (s.mem 28))
  let s3 := s2.assign a (countWord g (s.mem a))
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1,nextCount (g:=g) s1 28 (by rwa [p1]) (by simp [s1,Config.assign])]
    have same : s1.mem 28=s.mem 28 := by simp [s1,Config.assign]
    rw [same]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2,nextCount (g:=g) s2 a (by rwa [p2]) (by simp [s2,s1,Config.assign])]
    have same : s2.mem a=s.mem a := by simp [s2,s1,Config.assign,show a≠28 by omega,show a≠0 by omega]
    rw [same]
  dsimp only; rw [len,r3]
  refine ⟨?_,?_,?_,?_⟩
  · simp [s3,s2,Config.assign,show 28≠a by omega]
  · change s3.mem a=countWord g (s.mem a); simp [s3,Config.assign]
  · intro j h0 h28 ha; change j≠a at ha; simp [s3,s2,s1,Config.assign,h0,h28,ha]
  · intro u hu
    have writes : Writes ({0,28,a} : Finset ℕ) X := by
      cases g <;> repeat first | exact writesZero | apply writesCons rfl (by simp)
    exact (straight ω s has pc writes u hu).1

private def zeroRun (xs : List ℕ) : Program := xs.map fun i => .sub i i i

private theorem zeroEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (xs : List ℕ) :
    ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (zeroRun xs) → s.pc=e →
    ∀ a, (run P ω s xs.length).mem a=if a∈xs then 0 else s.mem a := by
  induction xs with
  | nil => intro e s _ _ a; rfl
  | cons x xs ih =>
    intro e s link pc a
    have has : PackedCodeAt P e ([.sub x x x]++zeroRun xs) := link
    have first : P[s.pc]?=some (.sub x x x) := by rw [pc]; simpa using leftCode has 0 (by simp)
    let d := s.assign x 0
    have head : run P ω s 1=d := by change step P ω s=_; simp [step,first,d]
    have dpc : d.pc=e+1 := by simp [d,Config.assign,pc]
    have tail := ih (e+1) d (rightCode has) dpc a
    rw [List.length_cons,Nat.add_comm,forward,head,tail]
    by_cases h : a∈xs <;> by_cases q : a=x <;> simp [h,q,d,Config.assign]

private theorem finishExec {w} (R B e done : ℕ) (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (pc : s.pc=e) (link : PackedCodeAt P e ((finish R B done).emit e)) :
    let r := row R B
    let q := bucket R B
    let l := last R B
    let p := parent R B
    let d := run P ω s 5
    d.pc=done ∧ d.mem r=0 ∧ d.mem q=0 ∧ d.mem l=0 ∧ d.mem p=0 ∧
    (∀ a, a≠r → a≠q → a≠l → a≠p → d.mem a=s.mem a) ∧
    (∀ u<5, (run P ω s u).pc=e+u) := by
  let xs := [row R B,bucket R B,last R B,parent R B]
  let d := run P ω s 4
  have has : PackedCodeAt P e (zeroRun xs++[.jmp done]) := link
  have eff : ∀ a,d.mem a=if a∈xs then 0 else s.mem a := zeroEffect P ω xs e s (leftCode has) pc
  let work : Finset ℕ := xs.toFinset
  have writes : Writes work (zeroRun xs) := by
    intro op hop
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hop
    exact ⟨j,List.mem_toFinset.mpr hj,rfl⟩
  have tickPC (u : ℕ) (hu : u ≤ 4) : (run P ω s u).pc=e+u := (straight ω s (leftCode has) pc writes u hu).1
  have op : P[d.pc]?=some (.jmp done) := by rw [show d.pc=e+4 from tickPC 4 le_rfl]; simpa only [show (zeroRun xs).length=4 from rfl,Nat.add_zero,List.getElem?_cons_zero] using rightCode has 0 (by simp)
  have last : run P ω s 5={d with pc:=done} := by rw [next s 4]; change step P ω d=_; simp only [step,op]
  dsimp only; rw [last]
  refine ⟨rfl,?_,?_,?_,?_,?_,fun u hu => tickPC u (by omega)⟩
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · rw [eff,if_pos (by simp [xs])]
  · intro a ar aq al ap; rw [eff,if_neg (by simp [xs,ar,aq,al,ap])]

theorem result : InstalledBankMetadataSpec :=
  ⟨fun R B e _ P ω s pages => idExec R B e P ω s pages,
   fun R b e _ g P ω s => countsExec R b e g P ω s,
   fun R B e done _ P ω s => finishExec R B e done P ω s⟩

end BankEraseProof.Metadata

namespace BankEraseProof.Branches

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem splitSign {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.neg r yes no).emit e)) :
    BankBranchLabels P e yes no ∧
    run P ω s 1={s with pc:=if (s.mem r).msb then e+1+no.size+1 else e+1} := by
  let n := e+1
  let jump := n+no.size
  let y := jump+1
  let z := y+yes.size
  have shape : (RelocatableBankBlock.neg r yes no).emit e=[.bltz r y]++(no.emit n++([.jmp z]++yes.emit y)) := by
    simp [RelocatableBankBlock.neg,n,jump,y,z,List.append_assoc]
  have has := shape ▸ link
  have op : P[e]?=some (.bltz r y) := by simpa using leftCode has 0 (by simp)
  have tail : PackedCodeAt P n (no.emit n++([.jmp z]++yes.emit y)) := rightCode has
  have edge : PackedCodeAt P jump ([.jmp z]++yes.emit y) := by simpa only [no.length] using rightCode tail
  have jmp : P[jump]?=some (.jmp z) := by simpa using leftCode edge 0 (by simp)
  have arms : BankBranchLabels P e yes no := ⟨leftCode tail,jmp,rightCode edge⟩
  refine ⟨arms,?_⟩
  change step P ω s=_
  cases test : (s.mem r).msb <;> simp only [step,pc,op,test,Bool.false_eq_true,if_false,if_true]; rfl

private def testCode (r : ℕ) : Program := [.one 0,.udiv 2 r r,.sub 2 2 0]

private theorem splitZero {w} (P : Program) (e r : ℕ) (yes no : RelocatableBankBlock)
    (ω : ℕ → BitVec w) (s : Config w) (hw : 0<w) (r0 : r≠0) (pc : s.pc=e)
    (link : PackedCodeAt P e ((RelocatableBankBlock.zero r yes no).emit e)) :
    BankBranchLabels P (e+3) yes no ∧
    let d := run P ω s 4
    d.pc=(if s.mem r=0 then (e+3)+1+no.size+1 else (e+3)+1) ∧
    (∀ a, a≠0 → a≠2 → d.mem a=s.mem a) ∧ ∀ u<4, (run P ω s u).pc=e+u := by
  have has : PackedCodeAt P e (testCode r++(RelocatableBankBlock.neg 2 yes no).emit (e+3)) := link
  have pre := leftCode has
  have op0 : P[e]?=some (.one 0) := by simpa [testCode] using pre 0 (by simp [testCode])
  have op1 : P[e+1]?=some (.udiv 2 r r) := by simpa [testCode] using pre 1 (by simp [testCode])
  have op2 : P[e+2]?=some (.sub 2 2 0) := by simpa [testCode] using pre 2 (by simp [testCode])
  let v := s.mem r
  let flag := v/v
  let s1 := s.assign 0 1
  let s2 := s1.assign 2 flag
  let s3 := s2.assign 2 (flag-1)
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have p3 : s3.pc=e+3 := by change s2.pc+1=_; omega
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp only [step,pc,op0,s1]
  have r2 : run P ω s 2=s2 := by
    rw [next s 1,r1]; simp only [step,p1,op1]
    have w : s1.mem r=v := by simp [s1,Config.assign,r0,v]
    rw [w,BitVec.udiv_eq]
  have r3 : run P ω s 3=s3 := by
    rw [next s 2,r2]; simp only [step,p2,op2]
    have f : s2.mem 2=flag := by simp [s2,Config.assign]
    have o : s2.mem 0=1 := by simp [s2,s1,Config.assign]
    rw [f,o]
  have split := splitSign P (e+3) 2 yes no ω s3 p3 (rightCode has)
  have toBranch : run P ω s 4=run P ω s3 1 := by rw [show 4=3+1 from rfl,forward,r3]
  have bit : (s3.mem 2).msb=decide (v=0) := by
    have mask : s3.mem 2=flag-1 := by simp [s3,Config.assign]
    rw [mask]; by_cases zero : v=0
    · have f : flag=0 := by simp [flag,zero]
      have h : (0 : BitVec w)-1=BitVec.allOnes w := (BitVec.zero_sub _).trans BitVec.neg_one_eq_allOnes
      rw [f,h,BitVec.msb_allOnes hw,decide_eq_true zero]
    · have f : flag=1 := by
        dsimp only [flag]; rw [BitVec.udiv_self]
        have ne : (v == 0#w)=false := beq_eq_false_iff_ne.mpr zero
        rw [ne]; rfl
      rw [decide_eq_false zero,f,show (1 : BitVec w)-1=0 by simp]; simp
  refine ⟨split.1,?_,?_,?_⟩
  · rw [toBranch,split.2]; change (if (s3.mem 2).msb then _ else _)=_
    rw [bit]; change (if decide (v=0) then _ else _)=(if v=0 then _ else _); simp
  · intro j h0 h2; rw [toBranch,split.2]; change s3.mem j=s.mem j; simp [s3,s2,s1,Config.assign,h0,h2]
  · intro u hu
    have writes : Writes ({0,2} : Finset ℕ) (testCode r) := by repeat first | exact writesZero | apply writesCons rfl (by decide)
    exact (straight ω s pre pc writes u (by change u ≤ 3; omega)).1

theorem result : InstalledBankBranchesSpec :=
  ⟨fun P e r yes no _ ω s => splitSign P e r yes no ω s,fun P e r yes no _ ω s => splitZero P e r yes no ω s⟩

end BankEraseProof.Branches

namespace BankEraseProof.Payload

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem rawDisjoint {R B b b' : ℕ} (hb : b<B) (hb' : b'<B) (j r k : ℕ) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) j (4*b'+k%2)≠
    packedPageField (sharedBankBase R B) (sharedBankStride B) r (4*b+2) := by
  have sm := Nat.mod_lt k (by decide : 0<2)
  apply disjointFields
  · unfold sharedBankStride; omega
  · unfold sharedBankStride; omega
  · omega

private theorem shape (R B b e : ℕ) :
    (payloadUpdate R B b).emit e=packedLiteral 8 (payloadLane (sharedBankBase R B) b)++
      (bankPayloadPutBlock++bankPageMinimumBlock) := by
  simp only [payloadUpdate,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq,
    RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil]

private theorem size (R B b : ℕ) :
    (payloadUpdate R B b).size=(packedLiteral 8 (payloadLane (sharedBankBase R B) b)).length+8+17 := by
  simpa only [shape,List.length_append,show bankPayloadPutBlock.length=8 from rfl,show bankPageMinimumBlock.length=17 from rfl,Nat.add_assoc]
    using ((payloadUpdate R B b).length 0).symm

theorem result (hput : PackedPutSpec) (hmin : RawBankPageMinimumSpec) : InstalledBankPayloadSpec := by
  intro R B b hb P e w ω s cells pages
  dsimp only; intro hw pc link view dir present fit
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let lane := payloadLane base b
  let L := packedLiteral 8 lane
  let d1 := run P ω s L.length
  let d2 := run P ω d1 8
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let r := pageNumber pages q
  let a := packedPageField base stride r (4*b+k%2)
  let m := packedPageField base stride r (4*b+2)
  let after := cells.update (b,k) (s.mem 10)
  have link' : PackedCodeAt P e (L++(bankPayloadPutBlock++bankPageMinimumBlock)) := shape R B b e ▸ link
  have pre := leftCode link'
  have rest := rightCode link'
  have s1 := straight ω s pre pc (literalWrites 8 lane) L.length le_rfl
  have fr1 (j : ℕ) (h0 : j≠0) (h8 : j≠8) : d1.mem j=s.mem j := s1.2.1 j (by simp [h0,h8])
  have d1six : d1.mem 6=s.mem 6 := fr1 6 (by decide) (by decide)
  have d1ten : d1.mem 10=s.mem 10 := fr1 10 (by decide) (by decide)
  have height : 16 ≤ base := by dsimp [base,sharedBankBase]; omega
  have stepSize : 4*B ≤ stride := by dsimp [stride,sharedBankStride]; omega
  have rowBound := pbound pages q
  have hf : 4*b+2<stride := by dsimp [stride,sharedBankStride]; omega
  have mFits : m<2^w := fieldBound fit (by dsimp [r]; omega) hf
  have laneSmall : lane ≤ m := by dsimp [lane,m,packedPageField,payloadLane]; omega
  have laneFits : lane<2^w := lt_of_le_of_lt laneSmall mFits
  have w8 : (d1.mem 8).toNat=lane := by
    change ((run P ω s L.length).mem 8).toNat=lane
    rw [literalWord P ω 8 lane (by decide) s pre pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt laneFits]
  have od1 (j : ℕ) : d1.mem (directorySlot j)=s.mem (directorySlot j) := by
    have := slot_odd j; exact fr1 _ (by omega) (by omega)
  have dir1 (j : ℕ) : (d1.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by
    rw [od1]; exact dir j
  have view1 : BankPayloadView base B d1 cells := by
    intro b' hb' k' hk
    have h := view b' hb' k' hk
    have n := payloadField (base:=base) s.mem pages dir b' k'
    have g : 32 ≤ payloadAddress s.mem base b' k' := n ▸ highField
    have same : payloadAddress d1.mem base b' k'=payloadAddress s.mem base b' k' := by simp only [payloadAddress,od1]
    dsimp only; rw [same,fr1 _ (by omega) (by omega)]; exact h
  have addr : payloadAddress d1.mem base b (d1.mem 6).toNat=a := by rw [d1six]; exact payloadField _ _ dir1 _ _
  have s2 := hput P (e+L.length) base B stride b pages (leftCode rest)
    (by omega) hb stepSize w ω d1 cells hw s1.1 w8 view1 dir1 (by rwa [d1six])
  dsimp only at s2
  rw [addr,d1six,d1ten] at s2
  obtain ⟨_,value,view2,_,s2tick⟩ := s2
  have f2 := (s2tick 8 le_rfl).2.1
  have pc2 := (s2tick 8 le_rfl).1
  have abig : 32 ≤ a := highField
  have mbig : 32 ≤ m := highField
  have evenA : a%2=0 := evenField _ _ _ _
  have evenM : m%2=0 := evenField _ _ _ _
  have six : d2.mem 6=s.mem 6 := (f2 6 (by decide) (by decide) (by decide) (by omega)).trans d1six
  have od2 (j : ℕ) : d2.mem (directorySlot j)=d1.mem (directorySlot j) := by
    have := slot_odd j; exact f2 _ (by omega) (by omega) (by omega) (by omega)
  have dir2 (j : ℕ) : (d2.mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j) := by rw [od2]; exact dir1 j
  have w82 : (d2.mem 8).toNat=lane := (congrArg BitVec.toNat (f2 8 (by decide) (by decide) (by decide) (by omega))).trans w8
  have rawAddr : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4=m := by
    rw [six,dir2]; dsimp [m,r,q,k,lane,packedPageField,payloadLane]; ring
  have raw := hmin P (e+L.length+8) (rightCode rest) w base B b ω d2 after hw height hb pc2 w82 view2
  dsimp only at raw
  have bound : (d2.mem (directorySlot (d2.mem 6).toNat)).toNat+payloadLane base b+4<2^w := rawAddr ▸ mFits
  specialize raw bound
  rw [rawAddr,six] at raw
  obtain ⟨minimum,_,_,f3,_,t3⟩ := raw
  let d3 := run P ω d2 17
  have od3 (j : ℕ) : d3.mem (directorySlot j)=d2.mem (directorySlot j) := by
    have := slot_odd j; exact f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have view3 : BankPayloadView base B d3 after := by
    intro b' hb' k' hk
    have old := view2 b' hb' k' hk
    have formula := payloadField (base:=base) d2.mem pages dir2 b' k'
    have high : 32 ≤ payloadAddress d2.mem base b' k' := formula ▸ highField
    have other : payloadAddress d2.mem base b' k'≠m := by rw [formula]; exact rawDisjoint hb hb' _ _ _
    have same : payloadAddress d3.mem base b' k'=payloadAddress d2.mem base b' k' := by simp only [payloadAddress,od3]
    dsimp only; rw [same,f3 _ (by omega) (by omega) (by omega) (by omega) (by omega) other]; exact old
  have total : run P ω s (payloadUpdate R B b).size=d3 := by rw [size,forward,forward]
  rw [total]
  refine ⟨view3,?_,minimum,?_,?_⟩
  · have ne : a≠m := rawDisjoint hb hb _ _ _
    exact (f3 a (by omega) (by omega) (by omega) (by omega) (by omega) ne).trans value
  · intro j h0 h2 h4 h8 h12 h14 nA nM
    exact (f3 j h0 h2 h4 h12 h14 nM).trans ((f2 j h0 h2 h4 nA).trans (fr1 j h0 h8))
  · intro u hu
    have ticks : (payloadUpdate R B b).size=L.length+8+17 := size _ _ _
    by_cases h : u ≤ L.length
    · exact (straight ω s pre pc (literalWrites 8 lane) u h).1
    · by_cases mid : u ≤ L.length+8
      · let j := u-L.length
        have uj : u=L.length+j := by dsimp [j]; omega
        have j8 : j ≤ 8 := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using (s2tick j j8).1
      · let j := u-(L.length+8)
        have uj : u=L.length+8+j := by dsimp [j]; omega
        have j17 : j ≤ 17 := by omega
        rw [uj,forward,forward]
        simpa only [Nat.add_assoc] using (t3 j j17).1

end BankEraseProof.Payload

namespace BankEraseProof.Repair

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2

private def loadWords (ps : List (ℕ×ℕ)) : Program := ps.flatMap fun p => packedLiteral p.1 p.2
private def loaded {w : ℕ} (a : ℕ) (ps : List (ℕ×ℕ)) (v : BitVec w) : BitVec w :=
  ps.foldl (fun z p => if a=p.1 then BitVec.ofNat w p.2 else z) v

private theorem loadEffect {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (ps : List (ℕ×ℕ))
    (ok : ∀ q∈ps, q.1≠0) : ∀ (e : ℕ) (s : Config w), PackedCodeAt P e (loadWords ps) → s.pc=e →
      ∀ a≠0, (run P ω s (loadWords ps).length).mem a=loaded a ps (s.mem a) := by
  induction ps with
  | nil => intro e s _ _ a _; rfl
  | cons p ps ih =>
    intro e s link pc a ha
    let x := packedLiteral p.1 p.2
    have split : loadWords (p::ps)=x++loadWords ps := rfl
    rw [split] at link ⊢
    let d := run P ω s x.length
    have head := leftCode link
    have mid := straight ω s head pc (literalWrites p.1 p.2) x.length le_rfl
    have word : d.mem a = if a=p.1 then BitVec.ofNat w p.2 else s.mem a := by
      by_cases h : a=p.1
      · subst a; rw [if_pos rfl]; exact literalWord P ω _ _ (ok p (by simp)) s head pc
      · simpa only [if_neg h] using mid.2.1 a (by simp [ha,h])
    rw [List.length_append,forward]
    have tail := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (e+x.length) d (rightCode link) mid.1 a ha
    exact tail.trans (congrArg (loaded a ps) word)

private theorem loadWrites (S : Finset ℕ) (ps : List (ℕ×ℕ)) (z : 0∈S) (ok : ∀ q∈ps,q.1∈S) :
    Writes S (loadWords ps) := by
  induction ps with
  | nil => exact writesZero
  | cons p ps ih =>
    apply writesAdd (writesLarger (literalWrites p.1 p.2) ?_) (ih (fun q h => ok q (List.mem_cons_of_mem p h)))
    intro j hj
    rcases Finset.mem_insert.mp hj with h|h
    · simpa only [h] using z
    · simpa only [Finset.mem_singleton.mp h] using ok p (by simp)

private def repairLiterals (R B b : ℕ) : List (ℕ×ℕ) :=
  [(8,2*sharedBankStride B),(12,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)),
   (16,packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)),(24,2)]

private def endSetup : Program := [.one 4,.sub 26 4 4,.sub 14 26 4]
private def setupCode (R B b src : ℕ) : Program :=
  [wordCopy 2 src]++(loadWords (repairLiterals R B b)++endSetup)

private theorem preludeWrites (R B b src : ℕ) : Writes installedRepairTemps (setupCode R B b src) := by
  apply writesAdd (writesCons rfl (by decide) writesZero)
  apply writesAdd (loadWrites _ _ (by decide) ?_)
  · repeat first | exact writesZero | apply writesCons rfl (by decide)
  · intro p hp
    simp only [repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> dsimp only <;> decide

private theorem preludeShape (R B b src e : ℕ) :
    (repair R B b src).emit e=setupCode R B b src++tournamentRepairBlock (e+(setupCode R B b src).length) := by
  simp only [repair,setupCode,repairLiterals,loadWords,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,
    RelocatableBankBlock.seq,RelocatableBankBlock.simple,RelocatableBankBlock.literal,RelocatableBankBlock.repairLoop,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,zero_add,endSetup]
  simp only [Nat.add_assoc]

private theorem preludeSize (R B b src : ℕ) : (repair R B b src).size=(setupCode R B b src).length+29 := by
  simpa only [preludeShape,List.length_append,show (tournamentRepairBlock (0+(setupCode R B b src).length)).length=29 from rfl]
    using ((repair R B b src).length 0).symm

private theorem endRun {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (link : PackedCodeAt P e endSetup) (pc : s.pc=e) :
    let d := run P ω s 3
    d.mem 4=1 ∧ d.mem 26=0 ∧ d.mem 14= ~~~(0 : BitVec w) ∧
    ∀ a, a≠4 → a≠26 → a≠14 → d.mem a=s.mem a := by
  have i0 : P[e]?=some (.one 4) := by simpa [endSetup] using link 0 (by decide)
  have i1 : P[e+1]?=some (.sub 26 4 4) := by simpa [endSetup] using link 1 (by decide)
  have i2 : P[e+2]?=some (.sub 14 26 4) := by simpa [endSetup] using link 2 (by decide)
  let d1 := s.assign 4 1
  let d2 := d1.assign 26 0
  let d3 := d2.assign 14 (~~~(0 : BitVec w))
  have s1 : run P ω s 1=d1 := by change step P ω s=_; simp only [step,pc,i0,d1]
  have s2 : run P ω s 2=d2 := by
    rw [next s 1,s1]; have pc1 : d1.pc=e+1 := by simp [d1,Config.assign,pc]
    simp [step,pc1,i1,d2]
  have s3 : run P ω s 3=d3 := by
    rw [next s 2,s2]; have pc2 : d2.pc=e+2 := by simp [d2,d1,Config.assign,pc,Nat.add_assoc]
    have minus : (0 : BitVec w)-1= ~~~(0: BitVec w) := by simp [BitVec.neg_one_eq_allOnes]
    simp only [step,pc2,i2]; change d2.assign 14 (d2.mem 26-d2.mem 4)=_
    have z : d2.mem 26=0 := by simp [d2,Config.assign]
    have one : d2.mem 4=1 := by simp [d2,d1,Config.assign]
    rw [z,one,minus]
  dsimp only; rw [s3]
  refine ⟨by simp [d3,d2,d1,Config.assign],by simp [d3,d2,Config.assign],by simp [d3,Config.assign],?_⟩
  intro a h4 h26 h14; simp [d3,d2,d1,Config.assign,h4,h26,h14]

private theorem setupRegs {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w)
    (R B b src i : ℕ) (pc : s.pc=e) (initial : s.mem src=BitVec.ofNat w i)
    (link : PackedCodeAt P e (setupCode R B b src)) :
    let d := run P ω s (setupCode R B b src).length
    d.mem 2=BitVec.ofNat w i ∧ d.mem 4=1 ∧ d.mem 8=BitVec.ofNat w (2*sharedBankStride B) ∧
    d.mem 12=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (4*b+2)) ∧
    d.mem 14= ~~~(0 : BitVec w) ∧ d.mem 16=BitVec.ofNat w (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B b)) ∧
    d.mem 24=BitVec.ofNat w 2 ∧ d.mem 26=0 := by
  let ps := repairLiterals R B b
  let L := loadWords ps
  let s1 := run P ω s 1
  let s2 := run P ω s1 L.length
  have shape : setupCode R B b src=[wordCopy 2 src]++(L++endSetup) := rfl
  rw [shape] at link
  have rest : PackedCodeAt P (e+1) (L++endSetup) := rightCode link
  have first : P[s.pc]?=some (wordCopy 2 src) := by rw [pc]; simpa using leftCode link 0 (by simp)
  have c1 : s1=s.assign 2 (s.mem src) := by change step P ω s=_; simp [step,first,wordCopy]
  have pc1 : s1.pc=e+1 := by rw [c1]; simp [Config.assign,pc]
  have copy : s1.mem 2=BitVec.ofNat w i := by rw [c1]; simpa [Config.assign] using initial
  have ok : ∀ q∈ps, q.1≠0 := by
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have writes : Writes installedRepairTemps L := by
    apply loadWrites _ _ (by decide)
    intro q h; simp only [ps,repairLiterals,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have pc2 : s2.pc=e+1+L.length := (straight ω s1 (leftCode rest) pc1 writes L.length le_rfl).1
  have vals : ∀a≠0,s2.mem a=loaded a ps (s1.mem a) := loadEffect P ω ps ok (e+1) s1 (leftCode rest) pc1
  have last := endRun P ω s2 (rightCode rest) pc2
  have total : run P ω s (setupCode R B b src).length=run P ω s2 3 := by
    rw [shape,List.length_append,List.length_append,forward,forward]; rfl
  dsimp only; rw [total]
  obtain ⟨one,zero,neg,frame⟩ := last
  refine ⟨?_,one,?_,?_,neg,?_,?_,zero⟩
  all_goals rw [frame _ (by decide) (by decide) (by decide),vals _ (by decide)]
  all_goals simp [loaded,ps,repairLiterals,copy]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem high {a : ℕ} (h : 28≤a) : a∉installedRepairTemps := by
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem result (hrepair : TournamentRepairRAMSpec) : InstalledBankRepairSpec := by
  intro R B b src hb P e w ω s n i keys cache
  dsimp only; intro hw hi fit pc index embedded kview cview
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let k := 4*b+2
  let c := sharedCacheField B b
  let K := packedPageField base stride 0 k
  let C := packedPageField base stride 0 c
  let X := setupCode R B b src
  let d := run P ω s X.length
  have shape := preludeShape R B b src e
  have size := preludeSize R B b src
  have installed : PackedCodeAt P e (X++tournamentRepairBlock (e+X.length)) := shape ▸ embedded
  have pre := leftCode installed
  have body : ∀j<29, P[e+X.length+j]?=(tournamentRepairBlock (e+X.length))[j]? := rightCode installed
  have setup := straight ω s pre pc (preludeWrites R B b src) X.length le_rfl
  have args := setupRegs P ω s R B b src i pc index pre
  obtain ⟨index',one,stepReg,kreg,ones,creg,two,zero⟩ := args
  have kk : k<stride := by dsimp [k,stride,sharedBankStride]; omega
  have cc : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have diff : k≠c := by dsimp [k,c,sharedCacheField]; omega
  have width : n<2^(w-1) := by
    apply lt_of_le_of_lt _ fit
    have := Nat.le_mul_of_pos_left (n+1) (show 0<sharedBankGuard R B+1 by omega)
    omega
  have kbig : 28≤K := by dsimp [K,base,sharedBankBase,packedPageField]; omega
  have cbig : 28≤C := by dsimp [C,base,sharedBankBase,packedPageField]; omega
  have kw : K+2*stride*n<2^w := by rw [coordinate]; exact fieldBound fit (by omega) kk
  have cw : C+2*stride*(2*n+1)<2^w := by rw [coordinate]; exact fieldBound fit le_rfl cc
  have separate (x y : ℕ) : K+2*stride*x≠C+2*stride*y := by
    rw [coordinate,coordinate]; exact disjointFields kk cc diff
  have keyIn (j : ℕ) (hj : 0<j) (hn : j≤n) :
      keys j<2^w ∧ cache j<2^w ∧ d.mem (K+2*stride*j)=BitVec.ofNat w (keys j) := by
    obtain ⟨a,bnd,v⟩ := kview j hj hn
    refine ⟨a,bnd,(setup.2.1 _ (high (by omega))).trans ?_⟩
    rw [coordinate]; exact v
  have cacheIn (j : ℕ) (hj : 0<j) : d.mem (C+2*stride*j)=tournamentCacheWord w n cache j := by
    rw [show d.mem (C+2*stride*j)=s.mem (C+2*stride*j) from setup.2.1 _ (high (by omega)),coordinate]
    exact cview j hj
  have result := hrepair P (e+X.length) body w ω d n i K C (2*stride) keys cache hw hi width
    (by dsimp [stride,sharedBankStride]; omega) kbig cbig kw cw separate setup.1 index' one stepReg kreg ones creg two zero
    keyIn cacheIn
  obtain ⟨exitPC,_,fields,frame,inside,_⟩ := result
  let L := 29*(tournamentPath i).length+2
  have lengthEq : (repair R B b src).size-29+29*(tournamentPath i).length+2=X.length+L := by
    dsimp [X,L]; omega
  rw [lengthEq]
  rw [forward]
  refine ⟨?_,?_,?_,?_⟩
  · have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
    exact exitPC.trans eq
  · intro j hj
    simpa only [C,c,base,stride,coordinate] using fields j hj
  · intro a ha off
    have sub : repairTemps ⊆ installedRepairTemps := by decide
    have short : a∉repairTemps := fun h => ha (sub h)
    exact (frame a short (fun j hj => by simpa only [C,c,base,stride,coordinate] using off j hj)).trans
      (setup.2.1 a ha)
  · intro u hu
    by_cases h : u<X.length
    · have hpc := (straight ω s pre pc (preludeWrites R B b src) u (by omega)).1
      rw [hpc]; dsimp [X] at h; omega
    · let j := u-X.length
      have split : u=X.length+j := by dsimp [j]; omega
      have lim : j<L := by omega
      rw [split,forward]
      obtain ⟨lo,up⟩ := inside j lim
      change e≤(run P ω d j).pc ∧ (run P ω d j).pc<e+(repair R B b src).size
      refine ⟨(Nat.le_add_right e X.length).trans lo,?_⟩
      have eq : e+X.length+29=e+(repair R B b src).size := by dsimp [X]; omega
      simpa only [←eq] using up

end BankEraseProof.Repair

namespace BankEraseProof.AllRepair

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private def array (R B j f : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B) j f
private def keyCell (R B b j : ℕ) := array R B j (4*b+2)
private def cacheCell (R B b j : ℕ) := array R B j (sharedCacheField B b)
private def linked (R B src : ℕ) (bs : List ℕ) : RelocatableBankBlock :=
  RelocatableBankBlock.chain (bs.map (fun b => repair R B b src))

private theorem awayTemps (R B j f : ℕ) : array R B j f∉installedRepairTemps := by
  have large : 28 ≤ array R B j f := by unfold array packedPageField sharedBankBase; omega
  simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega

private theorem fieldsSeparate {R B i j f g : ℕ} (hf : f<sharedBankStride B) (hg : g<sharedBankStride B) (ne : f≠g) :
    array R B i f≠array R B j g := by
  intro eq
  have z : sharedBankStride B*i+f=sharedBankStride B*j+g := by unfold array packedPageField at eq; omega
  exact ne (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using congrArg (·%sharedBankStride B) z)

private theorem kc {R B a b : ℕ} (ha : a<B) (hb : b<B) (i j : ℕ) : keyCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem cc {R B a b : ℕ} (ha : a<B) (hb : b<B) (ne : a≠b) (i j : ℕ) :
    cacheCell R B a i≠cacheCell R B b j := by
  apply fieldsSeparate
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField sharedBankStride; omega
  · unfold sharedCacheField; omega

private theorem byList (hr : InstalledBankRepairSpec) {R B src w n i : ℕ} (P : Program) (ω : ℕ → BitVec w)
    (keys cache : ℕ → ℕ → ℕ) (hw : 2 ≤ w) (hi : i ≤ n) (fit : bankFits (sharedBankGuard R B) w n)
    (stmp : src∉installedRepairTemps) (sdata : ∀ b<B, ∀ j∈tournamentPath i,src≠cacheCell R B b j)
    (bs : List ℕ) (uniq : bs.Nodup) (valid : ∀ b∈bs,b<B) :
    ∀ (e : ℕ) (s : Config w), s.pc=e → s.mem src=BitVec.ofNat w i → PackedCodeAt P e ((linked R B src bs).emit e) →
    (∀ b∈bs, ∀ j, 0<j → j ≤ n → keys b j<2^w ∧ cache b j<2^w ∧ s.mem (keyCell R B b j)=BitVec.ofNat w (keys b j)) →
    (∀ b∈bs, ∀ j, 0<j → s.mem (cacheCell R B b j)=tournamentCacheWord w n (cache b) j) →
    ∃ t : ℕ, t ≤ (linked R B src bs).size+bs.length*(29*(tournamentPath i).length+2) ∧
      let d := run P ω s t
      d.pc=e+(linked R B src bs).size ∧
      (∀ b∈bs, ∀ j, 0<j → d.mem (cacheCell R B b j)=
        tournamentCacheWord w n (refreshTournament n (keys b) (cache b) i) j) ∧
      (∀ a, a∉installedRepairTemps → (∀ b∈bs, ∀ j∈tournamentPath i,a≠cacheCell R B b j) → d.mem a=s.mem a) ∧
      (∀ u<t, e ≤ (run P ω s u).pc ∧ (run P ω s u).pc<e+(linked R B src bs).size) := by
  induction bs with
  | nil =>
    intro e s pc _ _ _ _
    have size : (linked R B src []).size=0 := rfl
    refine ⟨0,Nat.zero_le _,?_,?_,fun _ _ _ => rfl,fun _ hu => (Nat.not_lt_zero _ hu).elim⟩
    · change s.pc=e+(linked R B src []).size; rw [size,Nat.add_zero]; exact pc
    · intro b h; simp at h
  | cons b bs ih =>
    intro e s pc slot link keyIn cacheIn
    let x := repair R B b src
    let y := linked R B src bs
    let walk := 29*(tournamentPath i).length+2
    let t0 := x.size-29+29*(tournamentPath i).length+2
    let d := run P ω s t0
    have split : linked R B src (b::bs)=x.seq y := rfl
    have has : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := link
    have embedded : PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by simpa only [x.length] using rightCode has
    have bh : b<B := valid b (by simp)
    have tail (a : ℕ) (h : a∈bs) := valid a (List.mem_cons_of_mem b h)
    have hwit := hr R B b src bh P e w ω s n i (keys b) (cache b) hw hi fit pc slot (leftCode has)
      (keyIn b (by simp)) (cacheIn b (by simp))
    obtain ⟨endHead,outHead,headFrame,insideHead⟩ := hwit
    have keyTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) (hn : j ≤ n) :
        keys a j<2^w ∧ cache a j<2^w ∧ d.mem (keyCell R B a j)=BitVec.ofNat w (keys a j) := by
      obtain ⟨u,v,val⟩ := keyIn a (List.mem_cons_of_mem _ ha) j hj hn
      refine ⟨u,v,(headFrame _ (awayTemps _ _ _ _) (fun q _ => kc (tail a ha) bh j q)).trans val⟩
    have cacheTail (a : ℕ) (ha : a∈bs) (j : ℕ) (hj : 0<j) :
        d.mem (cacheCell R B a j)=tournamentCacheWord w n (cache a) j := by
      have ne : a≠b := by rintro rfl; exact uniq.notMem ha
      exact (headFrame _ (awayTemps _ _ _ _) (fun q _ => cc (tail a ha) bh ne j q)).trans
        (cacheIn a (List.mem_cons_of_mem _ ha) j hj)
    have keepSrc : d.mem src=BitVec.ofNat w i := (headFrame _ stmp (sdata b bh)).trans slot
    have later := ih uniq.tail tail (e+x.size) d endHead keepSrc embedded keyTail cacheTail
    obtain ⟨t1,time1,endPC,out,frame,labels⟩ := later
    have lengths : (linked R B src (b::bs)).size=x.size+y.size := rfl
    have endEq : e+x.size+y.size=e+(linked R B src (b::bs)).size := by rw [lengths,Nat.add_assoc]
    have time0 : t0 ≤ x.size+walk := by dsimp [t0,walk]; omega
    refine ⟨t0+t1,?_,?_,?_,?_,?_⟩
    · change t0+t1 ≤ (linked R B src (b::bs)).size+(b::bs).length*walk
      rw [lengths,List.length_cons,Nat.succ_mul]
      change t1 ≤ y.size+bs.length*walk at time1
      omega
    · rw [forward]; exact endPC.trans endEq
    · intro a ha j hj
      rw [forward]; change (run P ω d t1).mem (cacheCell R B a j)=_
      rcases List.mem_cons.mp ha with h|h
      · subst a
        have rest : (run P ω d t1).mem (cacheCell R B b j)=d.mem (cacheCell R B b j) :=
          frame _ (awayTemps _ _ _ _) fun a ha q _ => cc bh (tail a ha) (by rintro rfl; exact uniq.notMem ha) j q
        exact rest.trans (outHead j hj)
      · exact out a h j hj
    · intro a ha off; rw [forward]
      exact (frame a ha (fun b' h => off b' (List.mem_cons_of_mem _ h))).trans
        (headFrame a ha (off b (by simp)))
    · intro u hu
      by_cases h : u<t0
      · obtain ⟨lo,up⟩ := insideHead u h
        have bound : e+x.size ≤ e+(linked R B src (b::bs)).size := by rw [lengths]; omega
        exact ⟨lo,up.trans_le bound⟩
      · let j := u-t0
        have ueq : u=t0+j := by dsimp [j]; omega
        have jlt : j<t1 := by omega
        obtain ⟨lo,up⟩ := labels j jlt
        rw [ueq,forward]
        exact ⟨(Nat.le_add_right e x.size).trans lo,endEq ▸ up⟩

theorem result (hrepair : InstalledBankRepairSpec) : InstalledBankRepairAllSpec := by
  intro R B src e w P ω s n i keys cache
  dsimp only; intro hw hi fit pc row stmp sdata link keyIn cacheIn
  have witness := byList hrepair P ω keys cache hw hi fit stmp sdata (List.range B) List.nodup_range
    (fun _ h => List.mem_range.mp h) e s pc row link
    (fun b h => keyIn b (List.mem_range.mp h)) (fun b h => cacheIn b (List.mem_range.mp h))
  obtain ⟨t,time,exitPC,fields,fr,lab⟩ := witness
  rw [List.length_range] at time
  refine ⟨t,time,exitPC,fun b hb => fields b (List.mem_range.mpr hb),?_,lab⟩
  intro a ha off; exact fr a ha (fun b hb => off b (List.mem_range.mp hb))

end BankEraseProof.AllRepair

namespace BankEraseProof.StableImage

open DynBrooks

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem slot_half (k : ℕ) : directorySlot k / 2 = k / 2 := by
  calc
    _ = (k ||| 1) >>> 1 := by simp [directorySlot,Nat.shiftRight_eq_div_pow]
    _ = (k >>> 1) ||| (1 >>> 1) := Nat.shiftRight_or_distrib
    _ = _ := by simp [Nat.shiftRight_eq_div_pow]

private theorem identifies {pages : List ℕ} {row f q b k : ℕ} (nd : pages.Nodup) (pos : 0 < row)
    (fq : f%4 < 2) (look : pages[row-1]?=some q) (odd : q%2=1) (found : directorySlot k∈pages) :
    (f/4,2*(q/2)+f%4)=(b,k) ↔ row=pages.idxOf (directorySlot k)+1 ∧ f=4*b+k%2 := by
  have sk := slot_odd k
  have sh := slot_half k
  obtain ⟨valid,eq⟩ := List.getElem?_eq_some_iff.mp look
  have idx : pages.idxOf q=row-1 := by simpa only [← eq] using nd.idxOf_getElem (row-1) valid
  constructor
  · intro h
    have be := congrArg Prod.fst h
    have ke := congrArg Prod.snd h
    change f/4=b at be
    change 2*(q/2)+f%4=k at ke
    have qm : q=directorySlot k := by omega
    rw [qm] at idx
    exact ⟨by omega,by omega⟩
  · rintro ⟨reg,lane⟩
    have r : row-1=pages.idxOf (directorySlot k) := by omega
    rw [r,List.getElem?_idxOf found] at look
    have qm : directorySlot k=q := Option.some.inj look
    apply Prod.ext <;> dsimp only <;> omega

private theorem other_cell {w} (cells : (ℕ × ℕ) →₀ BitVec w) (target k bank q : ℕ) (v : BitVec w)
    (odd : q%2=1) (other : bank≠target ∨ q≠directorySlot k) :
    bankPageMinimum (cells.update (target,k) v) bank q=bankPageMinimum cells bank q := by
  have so := slot_odd k
  have sh := slot_half k
  have neq (p : ℕ) (hp : p<2) : (bank,2*(q/2)+p) ≠ (target,k) := by
    intro eq
    have bh := congrArg Prod.fst eq
    have kh := congrArg Prod.snd eq
    change bank=target at bh
    change 2*(q/2)+p=k at kh
    rcases other with out|out
    · exact out bh
    · apply out; omega
  have a : (bank,2*(q/2)) ≠ (target,k) := by simpa using neq 0 (by decide)
  have b := neq 1 (by decide)
  simp only [bankPageMinimum,Finsupp.update_apply,if_neg a,if_neg b]

private theorem liveOdd {w} {cells : (ℕ × ℕ) →₀ BitVec w} {pages : List ℕ} (live : LiveDirectoryPages cells pages) :
    ∀ q∈pages,q%2=1 := by
  intro q hq
  have mem := List.mem_toFinset.mpr hq
  rw [live.2] at mem
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp mem
  exact eq ▸ slot_odd a.2

private theorem image {w B b k : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (v : BitVec w) (newCache : ℕ → ℕ) (hb : b<B) (live : LiveDirectoryPages cells pages) (found : directorySlot k∈pages)
    (j f : ℕ) (hf : f<sharedBankStride B) :
    sharedLaneWord B pages (cells.update (b,k) v) (Function.update cache b newCache) j f =
      stableBankField B b k pages (cells.update (b,k) v) v newCache j f (sharedLaneWord B pages cells cache j f) := by
  let i := pages.idxOf (directorySlot k)+1
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let n := pages.length
  have ip : 0 < i := by dsimp [i]; omega
  have inside : i ≤ n := by simpa [i,n] using List.idxOf_lt_length_of_mem found
  have pl : p < 4*B := by dsimp [p]; omega
  have ml : m < 4*B := by dsimp [m]; omega
  have cl : 4*B < c := by dsimp [c,sharedCacheField]; omega
  have pp : p%4<2 := by dsimp [p]; omega
  have mm : m%4=2 := by dsimp [m]; omega
  change _=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else if 0<j ∧ f=c then _ else _
  by_cases out : j=0 ∨ pages.length<j
  · have jp : j≠i := by dsimp [n] at inside; omega
    simp only [sharedLaneWord,if_pos out,jp,false_and,if_false]
    by_cases h : 0<j ∧ f=c
    · have lt : pages.length<j := by omega
      simp only [if_pos h,tournamentCacheWord,if_neg (by omega : ¬ j ≤ pages.length)]
    · rw [if_neg h]
  · have pos : 0<j := by omega
    have le : j ≤ pages.length := by omega
    have idx : j-1<pages.length := by omega
    let bucket := pages[j-1]
    have get : pages[j-1]?=some bucket := List.getElem?_eq_getElem idx
    have odd : bucket%2=1 := liveOdd live _ (List.mem_of_getElem? get)
    have matchRow : j=i ↔ bucket=directorySlot k := by
      have atIdx : pages.idxOf bucket=j-1 := live.1.idxOf_getElem (j-1) idx
      constructor
      · intro same
        have atTarget : j-1=pages.idxOf (directorySlot k) := by dsimp [i] at same; omega
        rw [atTarget,List.getElem?_idxOf found] at get
        exact (Option.some.inj get).symm
      · intro h; rw [h] at atIdx; dsimp [i]; omega
    by_cases data : f<4*B
    · have nc : ¬(0<j ∧ f=c) := by omega
      by_cases payload : f%4<2
      · have nm : ¬(j=i ∧ f=m) := by omega
        simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_pos payload,
          Finsupp.update_apply,if_neg nm,if_neg nc]
        exact if_congr (identifies live.1 pos payload get odd found) rfl rfl
      · have np : ¬(j=i ∧ f=p) := by omega
        by_cases minField : f%4=2
        · simp only [sharedLaneWord,if_neg out,get,Option.getD_some,if_pos data,if_neg payload,if_pos minField,if_neg np,if_neg nc]
          by_cases target : j=i ∧ f=m
          · rw [if_pos target]
            have bank : f/4=b := by dsimp [m] at target; omega
            rw [bank,matchRow.mp target.1]
          · rw [if_neg target]
            have err : f/4≠b ∨ bucket≠directorySlot k := by
              by_cases same : bucket=directorySlot k
              · left; intro bank; apply target; exact ⟨matchRow.mpr same,by dsimp [m]; omega⟩
              · exact Or.inr same
            rw [other_cell cells b k (f/4) bucket v odd err]
        · have nm : ¬(j=i ∧ f=m) := by omega
          simp only [sharedLaneWord,if_neg out,if_pos data,if_neg payload,if_neg minField,if_neg np,if_neg nm,if_neg nc]
    · have np : ¬(j=i ∧ f=p) := by omega
      have nm : ¬(j=i ∧ f=m) := by omega
      by_cases header : f=4*B
      · have nc : ¬(0<j ∧ f=c) := by omega
        simp only [sharedLaneWord,if_neg out,if_neg data,if_pos header,if_neg np,if_neg nm,if_neg nc]
      · have good : f<5*B+1 := hf
        simp only [sharedLaneWord,if_neg out,if_neg data,if_neg header,if_pos good,if_neg np,if_neg nm,pos,true_and]
        by_cases isCache : f=c
        · have bank : f-(4*B+1)=b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_pos isCache,bank,Function.update_self,tournamentCacheWord,if_pos le]
        · have bank : f-(4*B+1)≠b := by dsimp [c,sharedCacheField] at isCache; omega
          simp only [if_neg isCache,Function.update_of_ne bank]

theorem result (hplan : SharedBankWritePlanSpec) : StableBankImageSpec := by
  refine ⟨fun _ _ _ _ cells pages cache v updated => image cells pages cache v updated,?_⟩
  intro R B w cells m st b k v m'
  dsimp only; intro hw hb hk found occupied fit size pages counts dir words
  let after := cells.update (b,k) v
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let newCache := refreshTournament st.pages.length (sharedRowKeys after st.pages b) (st.cache b) i
  have postPages : afterBankPages B cells st.pages b k v=st.pages := by simp [afterBankPages,found,occupied]
  have postCache : afterBankCache B cells st.pages st.cache b k v=Function.update st.cache b newCache := by
    funext a
    by_cases same : a=b
    · subst a; simp [afterBankCache,found,occupied,after,newCache,i,q]
    · simp [afterBankCache,found,occupied,same]
  have plan := hplan R B w cells m st b k v hb hk hw
  obtain ⟨_,_,_,_,_,_,assemble⟩ := plan
  rw [postPages,postCache] at assemble
  obtain ⟨newSt,_,_⟩ := assemble m' fit size (pages.trans st.pageWord) counts
    (fun p hp => by rw [dir p hp]; exact st.directory p hp) (by
      intro j f hf
      rw [words j f hf,st.arena j f hf]
      exact (image cells st.pages st.cache v newCache hb st.live found j f hf).symm)
  exact ⟨newSt⟩

end BankEraseProof.StableImage

namespace BankEraseProof.Actions

open DynBrooks DynApproxIdx.Main DynBrooks.PhysicalBankChanges

private def destination : Instr → Option ℕ
  | .one i | .udiv i .. | .mul i .. | .add i .. | .sub i .. | .bor i .. | .band i .. | .load i .. => some i
  | _ => none

private def Writes (S : Finset ℕ) (X : Program) : Prop :=
  ∀ ins ∈ X, ∃ d ∈ S, destination ins=some d

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem writesAdd {S : Finset ℕ} {X Y : Program} (h : Writes S X) (k : Writes S Y) :
    Writes S (X++Y) := by
  intro op hi
  cases List.mem_append.mp hi with
  | inl a => exact h _ a
  | inr b => exact k _ b

private theorem writesLarger {S T : Finset ℕ} {X : Program} (h : Writes S X) (hs : S ⊆ T) :
    Writes T X := by
  intro op hmem
  obtain ⟨d,hd,he⟩ := h _ hmem
  exact ⟨d,hs hd,he⟩

private theorem writesZero {S : Finset ℕ} : Writes S [] := by simp [Writes]

private theorem writesCons {S : Finset ℕ} {d : ℕ} {op : Instr} {X : Program}
    (ho : destination op=some d) (hd : d∈S) (h : Writes S X) : Writes S (op::X) := by
  intro ins hm
  rcases List.mem_cons.mp hm with hin|hin
  · subst ins; exact ⟨_,hd,ho⟩
  · exact h _ hin

private theorem assignStep {w d : ℕ} {P : Program} (op : Instr) {c : Config w}
    (ω : ℕ → BitVec w) (h : destination op=some d) (atPC : P[c.pc]?=some op) :
    ∃ word, step P ω c = c.assign d word := by
  cases op <;> simp only [destination,Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst d; simp only [step,atPC]; exact ⟨_,rfl⟩

private theorem straight {w start} {P X : Program} {S : Finset ℕ} (ω : ℕ → BitVec w) (c : Config w)
    (link : PackedCodeAt P start X) (hpc : c.pc=start) (h : Writes S X) (t : ℕ) (ht : t≤X.length) :
    let d := run P ω c t
    d.pc=start+t ∧ (∀ a∉S, d.mem a=c.mem a) ∧ d.input=c.input ∧ d.output=c.output ∧
      d.coinPos=c.coinPos := by
  induction t with
  | zero => exact ⟨hpc,fun _ _ => rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨pc,fr,inp,out,coin⟩ := ih (by omega)
    have hi : t<X.length := by omega
    let ins := X[t]
    obtain ⟨dst,mem,he⟩ := h ins (List.getElem_mem hi)
    have atPC : P[(run P ω c t).pc]?=some ins := by rw [pc,link t hi,List.getElem?_eq_getElem hi]
    obtain ⟨word,hupdate⟩ := assignStep _ ω he atPC
    dsimp only
    rw [next,hupdate]
    refine ⟨by change _+1=_; omega,?_,inp,out,coin⟩
    intro a ha
    simpa [Config.assign,Function.update_of_ne (by rintro rfl; exact ha mem : a≠dst)] using fr a ha


private theorem digitWrites (dst n : ℕ) : Writes {dst} (packedLiteralDigits dst n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [packedLiteralDigits]
    split
    · exact writesZero
    · apply writesAdd (ih (n/2) (by omega))
      split <;> repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem literalWrites (dst n : ℕ) : Writes {0,dst} (packedLiteral dst n) := by
  apply writesAdd _ (writesLarger (digitWrites dst n) (by simp))
  repeat first | exact writesZero | apply writesCons rfl (by simp)

private theorem digitWord {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (dst : ℕ) (hne : dst≠0)
    (n : ℕ) : ∀ (start : ℕ) (c : Config w), PackedCodeAt P start (packedLiteralDigits dst n) →
    c.pc=start → c.mem dst=0 → c.mem 0=1 →
    (run P ω c (packedLiteralDigits dst n).length).mem dst=BitVec.ofNat w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro start c link hpc hz hone
    by_cases hn : n=0
    · subst n
      simpa [packedLiteralDigits,run] using hz
    · let Q := packedLiteralDigits dst (n/2)
      let T : Program := if n%2=0 then [.add dst dst dst] else [.add dst dst dst,.add dst dst 0]
      have shape : packedLiteralDigits dst n=Q++T := by rw [packedLiteralDigits,dif_neg hn]
      rw [shape] at link ⊢
      let d := run P ω c Q.length
      have right := rightCode link
      have info := straight ω c (leftCode link) hpc (digitWrites dst (n/2)) Q.length le_rfl
      have mid : d.pc=start+Q.length := info.1
      have qword : d.mem dst=BitVec.ofNat w (n/2) := ih (n/2) (by omega) start c (leftCode link) hpc hz hone
      have unit : d.mem 0=1 := (info.2.1 0 (by simpa using Ne.symm hne)).trans hone
      have head : P[d.pc]?=some (.add dst dst dst) := by
        rw [mid]
        by_cases bit : n%2=0 <;> simpa [T,bit] using right 0 (by simp [T,bit])
      let d1 := d.assign dst (BitVec.ofNat w (n/2+n/2))
      have first : step P ω d = d1 := by
        simp only [step,head,qword,BitVec.ofNat_add_ofNat]
        rfl
      rw [List.length_append,forward]
      by_cases bit : n%2=0
      · have len : T.length=1 := by simp [T,bit]
        rw [len]
        change (step P ω d).mem dst=_
        rw [first]
        simp [d1,Config.assign,show n/2+n/2=n by omega]
      · have len : T.length=2 := by simp [T,bit]
        have pc1 : d1.pc=start+Q.length+1 := by change d.pc+1=_; rw [mid]
        have second : P[d1.pc]?=some (.add dst dst 0) := by
          rw [pc1]
          simpa [T,bit] using right 1 (by simp [T,bit])
        rw [len]
        change (step P ω (step P ω d)).mem dst=_
        rw [first]
        have dbl : d1.mem dst=BitVec.ofNat w (n/2+n/2) := by simp [d1,Config.assign]
        have one : d1.mem 0=1 := by simpa [d1,Config.assign,Ne.symm hne] using unit
        simp only [step,second,dbl,one,Config.assign,Function.update_self]
        rw [show BitVec.ofNat w (n/2+n/2) + 1=BitVec.ofNat w (n/2+n/2+1) from BitVec.ofNat_add_ofNat _ 1]
        congr 1; omega

private theorem literalWord {w start} (P : Program) (ω : ℕ → BitVec w) (dst n : ℕ) (hne : dst≠0)
    (c : Config w) (link : PackedCodeAt P start (packedLiteral dst n)) (hpc : c.pc=start) :
    (run P ω c (packedLiteral dst n).length).mem dst=BitVec.ofNat w n := by
  let X : Program := [.sub dst dst dst,.one 0]
  have code : PackedCodeAt P start (X++packedLiteralDigits dst n) := link
  have ha : P[c.pc]?=some (.sub dst dst dst) := by rw [hpc]; simpa [X] using leftCode code 0 (by simp [X])
  let c1 := c.assign dst 0
  have r1 : step P ω c=c1 := by simp [step,ha,c1]
  have hp : c1.pc=start+1 := by change c.pc+1=_; rw [hpc]
  have hb : P[c1.pc]?=some (.one 0) := by rw [hp]; simpa [X] using leftCode code 1 (by simp [X])
  let c2 := c1.assign 0 1
  have r2 : run P ω c 2=c2 := by
    change step P ω (step P ω c)=c2
    rw [r1]
    simp [step,hb,c2]
  have p2 : c2.pc=start+2 := by change c1.pc+1=_; rw [hp]
  have d2 : c2.mem dst=0 := by simp [c2,c1,Config.assign,hne]
  have u2 : c2.mem 0=1 := by simp [c2,Config.assign]
  change (run P ω c (X++packedLiteralDigits dst n).length).mem dst=_
  rw [List.length_append,forward,show X.length=2 from rfl,r2]
  exact digitWord P ω dst hne n (start+2) c2 (rightCode code) p2 d2 u2
private theorem literalMemory {w e} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (r n : ℕ) (nz : r≠0)
    (pc : s.pc=e) (link : PackedCodeAt P e (packedLiteral r n)) :
    (run P ω s (packedLiteral r n).length).mem=BankWordAction.applyMem (.literal r n) s.mem := by
  let L := packedLiteral r n
  let t := run P ω s L.length
  have frame := (straight ω s link pc (literalWrites r n) L.length le_rfl).2.1
  have val := literalWord P ω r n nz s link pc
  let head : Program := [.sub r r r,.one 0]
  have code : PackedCodeAt P e (head++packedLiteralDigits r n) := link
  have beg := leftCode code
  have op0 : P[e]?=some (.sub r r r) := by simpa [head] using beg 0 (by simp [head])
  have op1 : P[e+1]?=some (.one 0) := by simpa [head] using beg 1 (by simp [head])
  let s1 := s.assign r 0
  let s2 := s1.assign 0 1
  have r1 : run P ω s 1=s1 := by change step P ω s=_; simp [step,pc,op0,s1]
  have p1 : s1.pc=e+1 := by simp [s1,Config.assign,pc]
  have r2 : run P ω s 2=s2 := by rw [next s 1,r1]; simp only [step,p1,op1,s2]
  have p2 : s2.pc=e+2 := by change s1.pc+1=_; omega
  have small : L.length=2+(packedLiteralDigits r n).length := by simp [L,packedLiteral]; omega
  have zero : t.mem 0=1 := by
    change (run P ω s L.length).mem 0=_
    rw [small,forward,r2]
    have f := (straight ω s2 (rightCode code) p2 (digitWrites r n) _ le_rfl).2.1 0 (by simpa using Ne.symm nz)
    exact f.trans (by simp [s2,Config.assign])
  funext a
  change t.mem a=Function.update (Function.update s.mem 0 1) r (BitVec.ofNat w n) a
  by_cases same : a=r
  · subst a; simpa only [Function.update_self] using val
  · rw [Function.update_of_ne same]; by_cases isZero : a=0
    · subst a; simpa only [Function.update_self] using zero
    · rw [Function.update_of_ne isZero]; exact frame a (by simp [same,isZero])

private theorem single (op : BankWordAction) (valid : op.valid) {w} (P : Program) (e : ℕ)
    (ω : ℕ → BitVec w) (s : Config w) (pc : s.pc=e) (link : PackedCodeAt P e op.emit) :
    (run P ω s op.emit.length).mem=op.applyMem s.mem ∧
    ∀u ≤ op.emit.length,(run P ω s u).pc=e+u := by
  cases op with
  | literal d n =>
    exact ⟨literalMemory P ω s d n valid pc link,fun u hu => (straight ω s link pc (literalWrites d n) u hu).1⟩
  | _ =>
    have l := link 0 (by simp [BankWordAction.emit])
    simp only [Nat.add_zero,BankWordAction.emit,List.getElem?_cons_zero] at l
    constructor
    · change (step P ω s).mem=_
      simp only [step,pc,l,PhysicalBankChanges.wordCopy,BankWordAction.applyMem,Config.assign,BitVec.or_self]
    · intro u hu; change u ≤ 1 at hu
      interval_cases u
      · change s.pc=e+0; simpa only [Nat.add_zero] using pc
      · change (step P ω s).pc=e+1
        simp only [step,pc,l,PhysicalBankChanges.wordCopy,Config.assign]

theorem result : NativeWordActionsSpec := by
  intro ops valid
  induction ops with
  | nil =>
    intro P e w ω s pc _
    refine ⟨rfl,?_⟩
    intro u hu; change u ≤ 0 at hu; obtain rfl : u=0 := by omega
    change s.pc=e+0; simpa only [Nat.add_zero] using pc
  | cons op ops ih =>
    intro P e w ω s pc link
    let X := op.emit
    let Y := BankWordAction.code ops
    have pieces : BankWordAction.code (op::ops)=X++Y := rfl
    rw [pieces] at link ⊢
    let d := run P ω s X.length
    have h := single op (valid _ (by simp)) P e ω s pc (leftCode link)
    have dword : d.mem=op.applyMem s.mem := h.1
    have dpc : d.pc=e+X.length := h.2 _ le_rfl
    have tail := ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)) P (e+X.length) w ω d dpc (rightCode link)
    constructor
    · rw [List.length_append,forward]
      exact tail.1.trans (congrArg (BankWordAction.execute ops) dword)
    · intro u hu; rw [List.length_append] at hu
      by_cases small : u ≤ X.length
      · exact h.2 u small
      · let j := u-X.length
        have uj : u=X.length+j := by dsimp [j]; omega
        have lim : j ≤ Y.length := by omega
        rw [uj,forward]
        simpa only [Nat.add_assoc] using tail.2 j lim

end BankEraseProof.Actions

namespace BankEraseProof.Relocate

open DynBrooks DynApproxIdx.Main

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (t : ℕ) :
    run P ω s (t+1) = step P ω (run P ω s t) := Function.iterate_succ_apply' _ _ _

private theorem advance {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b) = run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem added {w} (s : Config w) (a : ℕ) (u : BitVec w) :
    usedCells (s.assign a u) ≤ usedCells s+1 := by
  let S := {i : ℕ | s.mem i ≠ 0}
  have sub : {i : ℕ | (s.assign a u).mem i ≠ 0} ⊆ insert a S := by
    intro i hi
    by_cases h : i=a
    · exact Or.inl h
    · exact Or.inr (by simpa [S,Config.assign,Function.update_of_ne h] using hi)
  exact (Set.encard_mono sub).trans (Set.encard_insert_le _ _)

private def plain : Instr → Prop
  | .store _ _ | .load _ _ | .add _ _ _ => True
  | _ => False

private theorem all_plain {n : ℕ} {v : Instr} (h : v ∈ relocatePageBlock n) : plain v := by
  induction n with
  | zero =>
    simp [relocatePageBlock] at h
    rcases h with rfl|rfl <;> trivial
  | succ n ih =>
    simp [relocatePageBlock] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rest <;> first | trivial | exact ih rest

private theorem plen (n : ℕ) : (relocatePageBlock n).length = 5*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [relocatePageBlock,ih]; omega

private theorem prefix_run {m entry w} {P : Program} {ω : ℕ → BitVec w} (c : Config w)
    (link : ∀ i < 5*m+2, P[entry+i]? = (relocatePageBlock m)[i]?) (start : c.pc=entry)
    (t : ℕ) (ht : t ≤ 5*m+2) :
    let d := run P ω c t
    d.pc=entry+t ∧ d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
      usedCells d ≤ usedCells c+(t:ℕ∞) := by
  induction t with
  | zero => exact ⟨start,rfl,rfl,rfl,by simp [run]⟩
  | succ t ih =>
    obtain ⟨pc,inp,out,coin,space⟩ := ih (by omega)
    have hlen : t < (relocatePageBlock m).length := by rw [plen]; omega
    let inst := (relocatePageBlock m)[t]
    have ip : P[(run P ω c t).pc]? = some inst := by
      rw [pc,link t (by omega),List.getElem?_eq_getElem hlen]
    have hplain : plain inst := all_plain (List.getElem_mem hlen)
    have act :
        let v := step P ω (run P ω c t)
        v.pc=(run P ω c t).pc+1 ∧ v.input=(run P ω c t).input ∧
        v.output=(run P ω c t).output ∧ v.coinPos=(run P ω c t).coinPos ∧
          usedCells v ≤ usedCells (run P ω c t)+1 := by
      clear_value inst
      cases inst <;> simp only [plain] at hplain <;> try contradiction
      all_goals simp only [step,ip]
      all_goals exact ⟨rfl,rfl,rfl,rfl,added _ _ _⟩
    rw [next]
    refine ⟨by rw [act.1,pc]; omega,act.2.1.trans inp,act.2.2.1.trans out,
      act.2.2.2.1.trans coin,act.2.2.2.2.trans ?_⟩
    simpa [add_assoc] using add_le_add_left space 1

private theorem advance_page_word {w : ℕ} (before after : ℕ → BitVec w)
    (src dst m moved retired : ℕ) (v : BitVec w)
    (sl : 16 ≤ src) (dl : 16 ≤ dst) (se : src%2=0) (de : dst%2=0)
    (sep : src = dst ∨ src+2*(m+1) ≤ dst ∨ dst+2*(m+1) ≤ src)
    (one : ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → after a =
      (if a=src then 0 else if a=dst then before src else before a))
    (a : ℕ) (h0 : a ≠ 0) (h2 : a ≠ 2) (h4 : a ≠ 4) :
    relocatedRead after (src+2) (dst+2) m moved retired v a =
    relocatedRead before src dst (m+1) moved retired v a := by
  by_cases ret : a=retired
  · simp [relocatedRead,ret]
  by_cases mov : a=moved
  · simp only [relocatedRead,if_neg ret,if_pos mov]
  simp only [relocatedRead,if_neg ret,if_neg mov]
  have nextS : inPage a src (m+1) ↔ a=src ∨ inPage a (src+2) m := by unfold inPage; omega
  have nextD : inPage a dst (m+1) ↔ a=dst ∨ inPage a (dst+2) m := by unfold inPage; omega
  by_cases hS : inPage a (src+2) m
  · rw [if_pos hS,if_pos (nextS.mpr (Or.inr hS))]
  rw [if_neg hS]
  by_cases isSrc : a=src
  · have hD : ¬inPage a (dst+2) m := by unfold inPage; omega
    rw [if_neg hD,one a h0 h2 h4,if_pos isSrc,if_pos (nextS.mpr (Or.inl isSrc))]
  have oldS : ¬inPage a src (m+1) := fun e => (nextS.mp e).elim isSrc hS
  rw [if_neg oldS]
  by_cases hD : inPage a (dst+2) m
  · rw [if_pos hD,if_pos (nextD.mpr (Or.inr hD))]
    have coord : src+2+(a-(dst+2)) = src+(a-dst) := by unfold inPage at hD; omega
    let j := src+(a-dst)
    have hbound : src < j ∧ j < src+2*(m+1) := by dsimp [j]; unfold inPage at hD; omega
    have nd : j ≠ dst := by unfold inPage at hD hS; dsimp [j] at *; omega
    rw [coord,one j (by omega) (by omega) (by omega),if_neg (by omega : j≠src),if_neg nd]
  rw [if_neg hD,one a h0 h2 h4,if_neg isSrc]
  by_cases isDst : a=dst
  · rw [if_pos isDst,if_pos (nextD.mpr (Or.inl isDst)),isDst,Nat.sub_self,Nat.add_zero]
  · have oldD : ¬inPage a dst (m+1) := fun e => (nextD.mp e).elim isDst hD
    rw [if_neg isDst,if_neg oldD]

private theorem first_word {m entry w} {P : Program} {ω : ℕ → BitVec w}
    (c : Config w) (src dst : ℕ)
    (link : ∀ i < 5*(m+1)+2, P[entry+i]? = (relocatePageBlock (m+1))[i]?)
    (hp : c.pc=entry) (hs : c.mem 2=BitVec.ofNat w src)
    (hd : c.mem 4=BitVec.ofNat w dst) (h6 : c.mem 6=BitVec.ofNat w 2)
    (h8 : c.mem 8=0) (sl : 16 ≤ src) (dl : 16 ≤ dst) (sw : src<2^w) (dw : dst<2^w) :
    let d := run P ω c 5
    d.pc=entry+5 ∧ d.mem 2=BitVec.ofNat w (src+2) ∧ d.mem 4=BitVec.ofNat w (dst+2) ∧
      ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → d.mem a =
        (if a=src then 0 else if a=dst then c.mem src else c.mem a) := by
  have i0 : P[entry]? = some (.load 0 2) := by simpa [relocatePageBlock] using link 0 (by omega)
  have i1 : P[entry+1]? = some (.store 4 0) := by simpa [relocatePageBlock] using link 1 (by omega)
  have i2 : P[entry+2]? = some (.store 2 8) := by simpa [relocatePageBlock] using link 2 (by omega)
  have i3 : P[entry+3]? = some (.add 2 2 6) := by simpa [relocatePageBlock] using link 3 (by omega)
  have i4 : P[entry+4]? = some (.add 4 4 6) := by simpa [relocatePageBlock] using link 4 (by omega)
  let s1 := c.assign 0 (c.mem src)
  let s2 := s1.assign dst (c.mem src)
  let s3 := s2.assign src 0
  let s4 := s3.assign 2 (BitVec.ofNat w (src+2))
  let s5 := s4.assign 4 (BitVec.ofNat w (dst+2))
  have r1 : run P ω c 1 = s1 := by
    change step P ω c = _
    simp [step,hp,i0,hs,s1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sw]
  have r2 : run P ω c 2 = s2 := by
    rw [next c 1,r1]
    have pc : s1.pc=entry+1 := by simp [s1,Config.assign,hp]
    have d4 : (s1.mem 4).toNat=dst := by simp [s1,Config.assign,hd,Nat.mod_eq_of_lt dw]
    have data : s1.mem 0=c.mem src := by simp [s1,Config.assign]
    simp [step,pc,i1,d4,data,s2]
  have frame2 (a : ℕ) (nz : a≠0) (dd : a≠dst) : s2.mem a = c.mem a := by
    simp [s2,s1,Config.assign,Function.update_of_ne dd,Function.update_of_ne nz]
  have frame3 (a : ℕ) (nz : a≠0) (dd : a≠dst) (ss : a≠src) : s3.mem a = c.mem a := by
    simpa [s3,Config.assign,Function.update_of_ne ss] using frame2 a nz dd
  have r3 : run P ω c 3 = s3 := by
    rw [next c 2,r2]
    have pc : s2.pc=entry+2 := by simp [s2,s1,Config.assign,hp,Nat.add_assoc]
    have sp : (s2.mem 2).toNat=src := by
      rw [frame2 2 (by decide) (by omega),hs,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sw]
    have zero : s2.mem 8=0 := (frame2 8 (by decide) (by omega)).trans h8
    simp [step,pc,i2,sp,zero,s3]
  have r4 : run P ω c 4 = s4 := by
    rw [next c 3,r3]
    have pc : s3.pc=entry+3 := by simp [s3,s2,s1,Config.assign,hp,Nat.add_assoc]
    have p2 := (frame3 2 (by decide) (by omega) (by omega)).trans hs
    have d6 := (frame3 6 (by decide) (by omega) (by omega)).trans h6
    simp [step,pc,i3,p2,d6,s4,BitVec.ofNat_add_ofNat]
  have r5 : run P ω c 5 = s5 := by
    rw [next c 4,r4]
    have pc : s4.pc=entry+4 := by simp [s4,s3,s2,s1,Config.assign,hp,Nat.add_assoc]
    have p4 : s4.mem 4=BitVec.ofNat w dst := by
      simpa [s4,Config.assign] using (frame3 4 (by decide) (by omega) (by omega)).trans hd
    have d6 : s4.mem 6=BitVec.ofNat w 2 := by
      simpa [s4,Config.assign] using (frame3 6 (by decide) (by omega) (by omega)).trans h6
    simp [step,pc,i4,p4,d6,s5,BitVec.ofNat_add_ofNat]
  dsimp only
  rw [r5]
  refine ⟨by simp [s5,s4,s3,s2,s1,Config.assign,hp,Nat.add_assoc],
    by simp [s5,s4,Config.assign],by simp [s5,Config.assign],?_⟩
  intro a h0 h2 h4
  simp only [s5,s4,s3,s2,s1,Config.assign,Function.update_of_ne h4,Function.update_of_ne h2]
  by_cases aS : a=src
  · simp [aS]
  · rw [Function.update_of_ne aS,if_neg aS]
    by_cases aD : a=dst
    · simp [aD]
    · simp [Function.update_of_ne h0,aD]

private theorem sweep {P : Program} {w : ℕ} (ω : ℕ → BitVec w) (m entry : ℕ) (c : Config w)
    (src dst moved retired : ℕ)
    (link : ∀ i < 5*m+2, P[entry+i]? = (relocatePageBlock m)[i]?)
    (hp : c.pc=entry) (hs : c.mem 2=BitVec.ofNat w src)
    (hd : c.mem 4=BitVec.ofNat w dst) (h6 : c.mem 6=BitVec.ofNat w 2)
    (h8 : c.mem 8=0) (hm : (c.mem 10).toNat = moved) (hr : (c.mem 12).toNat = retired)
    (mo : moved%2=1) (ro : retired%2=1) (sl : 16 ≤ src) (dl : 16 ≤ dst)
    (se : src%2=0) (de : dst%2=0)
    (sep : src = dst ∨ src+2*m ≤ dst ∨ dst+2*m ≤ src)
    (safe : ∀ i < m, src+2*i < 2^w ∧ dst+2*i < 2^w) :
    let d := run P ω c (5*m+2)
    d.mem 2=BitVec.ofNat w (src+2*m) ∧ d.mem 4=BitVec.ofNat w (dst+2*m) ∧
      ∀ a, a ≠ 0 → a ≠ 2 → a ≠ 4 → d.mem a =
        relocatedRead c.mem src dst m moved retired (c.mem 14) a := by
  induction m generalizing entry c src dst with
  | zero =>
    have i0 : P[entry]? = some (.store 10 14) := by simpa [relocatePageBlock] using link 0 (by decide)
    have i1 : P[entry+1]? = some (.store 12 8) := by simpa [relocatePageBlock] using link 1 (by decide)
    let s1 := c.assign moved (c.mem 14)
    let s2 := s1.assign retired 0
    have r1 : run P ω c 1 = s1 := by
      change step P ω c = _
      simp [step,hp,i0,hm,s1]
    have r2 : run P ω c 2 = s2 := by
      rw [next c 1,r1]
      have hpc : s1.pc=entry+1 := by simp [s1,Config.assign,hp]
      have rd : (s1.mem 12).toNat=retired := by
        simpa [s1,Config.assign,Function.update_of_ne (by omega : 12≠moved)] using hr
      have zero : s1.mem 8=0 := by
        simpa [s1,Config.assign,Function.update_of_ne (by omega : 8≠moved)] using h8
      simp [step,hpc,i1,rd,zero,s2]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,r2]
    refine ⟨?_,?_,?_⟩
    · simpa [s2,s1,Config.assign,Function.update_of_ne (by omega : 2≠retired),
        Function.update_of_ne (by omega : 2≠moved)] using hs
    · simpa [s2,s1,Config.assign,Function.update_of_ne (by omega : 4≠retired),
        Function.update_of_ne (by omega : 4≠moved)] using hd
    · intro a _ _ _
      have emptyS : ¬inPage a src 0 := by unfold inPage; omega
      have emptyD : ¬inPage a dst 0 := by unfold inPage; omega
      simp only [relocatedRead,if_neg emptyS,if_neg emptyD]
      by_cases ar : a=retired <;> by_cases am : a=moved <;>
        simp [s2,s1,Config.assign,Function.update,ar,am]
  | succ m ih =>
    obtain ⟨sw,dw⟩ := safe 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at sw dw
    let d := run P ω c 5
    obtain ⟨at5,p2,p4,one⟩ := first_word (ω:=ω) c src dst link hp hs hd h6 h8 sl dl sw dw
    have stable (a : ℕ) (ha : a=6 ∨ a=8 ∨ a=10 ∨ a=12 ∨ a=14) : d.mem a = c.mem a := by
      rw [show d.mem a = _ from one a (by omega) (by omega) (by omega)]
      simp only [if_neg (by omega : a≠src),if_neg (by omega : a≠dst)]
    have tail (i : ℕ) (hi : i < 5*m+2) :
        P[entry+5+i]? = (relocatePageBlock m)[i]? := by
      have he : entry+5+i = entry+(i+5) := by omega
      rw [he,link (i+5) (by omega)]
      simp [relocatePageBlock]
    have inner := ih (entry+5) d (src+2) (dst+2) tail at5 p2 p4
      ((stable 6 (by simp)).trans h6) ((stable 8 (by simp)).trans h8)
      (by rw [stable 10 (by simp),hm]) (by rw [stable 12 (by simp),hr])
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i hi => by obtain ⟨a,b⟩ := safe (i+1) (by omega); constructor <;> omega)
    obtain ⟨r2,r4,data⟩ := inner
    have ticks : 5*(m+1)+2=5+(5*m+2) := by omega
    rw [ticks,advance]
    refine ⟨?_,?_,?_⟩
    · convert r2 using 1
      congr 1
      omega
    · convert r4 using 1
      congr 1
      omega
    · intro a h0 h2 h4
      rw [show (run P ω (run P ω c 5) (5*m+2)).mem a = _ from data a h0 h2 h4,
        stable 14 (by simp)]
      exact advance_page_word c.mem d.mem src dst m moved retired (c.mem 14)
        sl dl se de sep one a h0 h2 h4

theorem result : RelocatePageSpec := by
  intro P entry m link w ω c src dst moved retired hp hs hd h6 h8 hm hr mo ro sl dl se de sep safe
  obtain ⟨p2,p4,data⟩ := sweep ω m entry c src dst moved retired link
    hp hs hd h6 h8 hm hr mo ro sl dl se de sep safe
  have final := prefix_run (ω:=ω) c link hp (5*m+2) le_rfl
  refine ⟨final.1,p2,p4,data,?_⟩
  intro t ht
  obtain ⟨_,inp,out,coin,space⟩ := prefix_run (ω:=ω) c link hp t ht
  refine ⟨inp,out,coin,space.trans ?_⟩
  gcongr

end BankEraseProof.Relocate

namespace BankEraseProof.Layout

open DynBrooks
private theorem cache_eq {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (j f : ℕ) (pos : 0<j) (lo : 4*B<f) (hi : f<sharedBankStride B) :
    sharedLaneWord B pages cells cache j f=tournamentCacheWord w pages.length (cache (f-(4*B+1))) j := by
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,show ¬(j=0 ∨ pages.length<j) by omega,le,
        show ¬ f<4*B by omega,show f≠4*B by omega,show f<5*B+1 from hi]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]
private theorem noncache {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (x y : ℕ → ℕ → ℕ)
    (j f : ℕ) (other : ¬(0<j ∧ 4*B<f)) : sharedLaneWord B pages cells x j f=sharedLaneWord B pages cells y j f := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · simp [sharedLaneWord]
  · have fle : f ≤ 4*B := by omega
    rcases lt_or_eq_of_le fle with lt|rfl <;> simp_all [sharedLaneWord]
private theorem clear_last {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (j f : ℕ) (non : 0<pages.length) (hf : f<sharedBankStride B) :
    retiringBankField B pages cells cache j f =
      if j=pages.length ∧ 4*B<f then 0 else sharedLaneWord B pages cells cache j f := by
  unfold retiringBankField
  by_cases cc : 0<j ∧ 4*B<f
  · rw [if_pos cc,cache_eq _ _ _ _ _ cc.1 cc.2 hf]
    unfold tournamentCacheWord;split_ifs <;> first | rfl | omega
  · simp [cc,show ¬(j=pages.length ∧ 4*B<f) by omega]
private theorem relocate_image {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (r moved j f : ℕ) (hr : r<pages.length) (hm : pages[pages.length-1]?=some moved)
    (hf : f<sharedBankStride B) :
    let L := compactPageOrder pages r moved
    sharedLaneWord B L cells cache j f =
      if f≤4*B then
        if j=pages.length then 0 else if j=r+1 then retiringBankField B pages cells cache pages.length f else retiringBankField B pages cells cache j f
      else retiringBankField B pages cells cache j f := by
  let L := compactPageOrder pages r moved
  have hlen : L.length=pages.length-1 := by simp [L,compactPageOrder]
  change sharedLaneWord B L cells cache j f = _
  by_cases low : f≤4*B
  · rw [if_pos low]
    have no (s : ℕ) : ¬(0<s ∧ 4*B<f) := by omega
    simp only [retiringBankField,if_neg (no _)]
    by_cases last : j=pages.length
    · simp [last,sharedLaneWord,show L.length<pages.length by omega]
    by_cases zero : j=0
    · simp [zero,sharedLaneWord,show pages.length≠0 by omega]
    by_cases inside : j ≤ L.length
    · have old : ¬(j=0 ∨ pages.length<j) := by omega
      have new : ¬(j=0 ∨ L.length<j) := by omega
      have lim : j-1<pages.length-1 := by omega
      by_cases target : j=r+1
      · have idx : j-1=r := by omega
        have rf : r<pages.dropLast.length := by simpa [idx] using lim
        have hit : L[j-1]?=some moved := by simp [L,compactPageOrder,idx,List.getElem?_set,rf] <;> omega
        rw [if_neg last,if_pos target]
        simp only [sharedLaneWord,if_neg new,if_neg (show ¬(pages.length=0 ∨ pages.length<pages.length) by omega),hit,hm]
        rcases lt_or_eq_of_le low with yes|yes <;> simp [yes]
      · have dif : r≠j-1 := by omega
        have hit : L[j-1]?=pages[j-1]? := by
          dsimp only [L];rw [compactPageOrder,List.getElem?_set,if_neg dif,List.getElem?_dropLast,if_pos lim]
        simp [last,target,sharedLaneWord,old,new,hit]
    · have jbig : pages.length<j := by omega
      simp [last,show j≠r+1 by omega,sharedLaneWord,jbig,show L.length<j by omega]
  · have high : 4*B<f := by omega
    rw [if_neg low]
    by_cases zero : j=0
    · simp [zero,sharedLaneWord,retiringBankField]
    · simp [retiringBankField,show 0<j by omega,high,cache_eq L cells cache j f (by omega) high hf,hlen]
private theorem refresh_agree (n : ℕ) (x y cache : ℕ → ℕ) (i : ℕ) (le : i≤n)
    (same : ∀ j, 0<j → j≤n → x j=y j) : refreshTournament n x cache i=refreshTournament n y cache i := by
  induction i using Nat.strong_induction_on generalizing cache with
  | h i ih =>
    by_cases z : i=0
    · simp [z,refreshTournament,tournamentPath]
    · have eq : bankNodeMin n x cache i=bankNodeMin n y cache i := by simp [bankNodeMin,same i (by omega) le]
      have unwind (k : ℕ → ℕ) : refreshTournament n k cache i =
          refreshTournament n k (Function.update cache i (bankNodeMin n k cache i)) (i/2) := by
        unfold refreshTournament;rw [tournamentPath,dif_neg z];rfl
      rw [unwind x,unwind y,eq];exact ih _ (by omega) _ (by omega)
private theorem after_key {w} (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (r moved b : ℕ)
    (hr : r<pages.length) (hm : pages[pages.length-1]?=some moved)
    (j : ℕ) (hj : 0<j) (hi : j≤pages.length-1) :
    erasedKeys pages.length (sharedRowKeys cells pages b) (r+1) j=sharedRowKeys cells (compactPageOrder pages r moved) b j := by
  have lim : j-1<pages.length-1 := by omega
  have non : pages.length≠0 := by omega
  by_cases target : j=r+1
  · subst j
    have rf : r<pages.length-1 := by omega
    have lt : r+1<pages.length := by omega
    simp [erasedKeys,lt,compactPageOrder,sharedRowKeys,rf,non,hm]
  · have diff : r≠j-1 := by omega
    have id : (compactPageOrder pages r moved)[j-1]?=pages[j-1]? := by
      rw [compactPageOrder,List.getElem?_set,if_neg diff,List.getElem?_dropLast,if_pos lim]
    unfold erasedKeys
    split <;> simp [Function.update_of_ne target,sharedRowKeys,id]
theorem result : RetiringBankLayoutSpec := by
  constructor
  · intro w B b k cells pages cache v mem empty
    let r := pages.idxOf (directorySlot k)
    have hr : r<pages.length := List.idxOf_lt_length_of_mem mem
    have len : pages.length-1<pages.length := by omega
    let moved := pages[pages.length-1]
    have hm : pages[pages.length-1]?=some moved := List.getElem?_eq_getElem len
    simp only [afterBankPages,mem,if_true,empty,Bool.false_eq_true,if_false,hm,Option.getD_some]
    refine ⟨by simp [compactPageOrder],?_,?_,?_,?_⟩
    · intro j f hf;exact clear_last _ _ _ _ _ (by omega) hf
    · intro j f hf
      unfold retiringBankField
      split <;> rename_i h
      · rfl
      · exact noncache _ _ _ _ _ _ h
    · intro j f hf;exact relocate_image _ _ _ r moved j f hr hm hf
    · intro a
      simp only [afterBankCache,mem,if_true,empty,Bool.false_eq_true,if_false,erasedCache]
      by_cases le : r+1<pages.length
      · change (if r+1<pages.length then _ else _) = (if r+1<pages.length then _ else _)
        rw [if_pos le,if_pos le]
        exact refresh_agree _ _ _ _ _ (by omega) (after_key _ _ _ _ a hr hm)
      · change (if r+1<pages.length then _ else _) = (if r+1<pages.length then _ else _)
        rw [if_neg le,if_neg le];rfl
  · intro w B pages cells cache j f hf pos le
    unfold retiringBankField
    by_cases high : 4*B<f
    · rw [if_pos ⟨pos,high⟩,cache_eq _ _ _ _ _ pos high hf]
      simp [tournamentCacheWord,le,show j≤pages.length by omega]
    · simp [high]

end BankEraseProof.Layout

namespace BankEraseProof.Clear

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private def headOps (R B : ℕ) : List BankWordAction :=
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  [.literal 14 (2*stride),.mul 18 (last R B) 14,.literal 4 (packedPageField base stride 0 (sharedCacheField B 0)),
   .add 4 4 18,.sub 2 4 4,.literal 12 2]

private def tile : List BankWordAction := [.store 4 2,.add 4 4 12]
private def paint : ℕ → List BankWordAction | 0 => [] | n+1 => tile++paint n
private def clearOps (R B : ℕ) : List BankWordAction := headOps R B++paint B

private theorem paintCode (xs : List ℕ) : ∀e,
    (RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit e=
      BankWordAction.code (paint xs.length) := by
  induction xs with
  | nil => intro e; rfl
  | cons a xs ih =>
    intro e
    change [.store 4 2,.add 4 4 12]++(RelocatableBankBlock.chain (xs.map (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12]))).emit (e+2)=BankWordAction.code (tile++paint xs.length)
    rw [ih]
    simp only [BankWordAction.code,List.flatMap_append]; rfl

private theorem shape (R B e : ℕ) : (clearLastCaches R B).emit e=BankWordAction.code (clearOps R B) := by
  have chunks (site : ℕ) : (RelocatableBankBlock.allBanks B (fun _ => RelocatableBankBlock.simple [.store 4 2,.add 4 4 12])).emit site=
      BankWordAction.code (paint B) := by unfold RelocatableBankBlock.allBanks; simpa only [List.length_range] using paintCode (List.range B) site
  simp only [clearLastCaches,RelocatableBankBlock.chain,List.foldr_cons,List.foldr_nil,RelocatableBankBlock.seq]
  rw [chunks]
  simp only [RelocatableBankBlock.simple,RelocatableBankBlock.literal,List.append_nil,clearOps,headOps,
    BankWordAction.code,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,BankWordAction.emit,List.append_assoc]
  rfl

private theorem valid (R B : ℕ) : ∀op∈clearOps R B,op.valid := by
  have head : ∀ op∈headOps R B,op.valid := by
    intro op h
    simp only [headOps,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
  have rest (l : ℕ) : ∀ op∈paint l,op.valid := by
    induction l with
    | zero => simp [paint]
    | succ l ih =>
      intro op mem
      cases List.mem_append.mp mem with
      | inr h => exact ih _ h
      | inl h => simp only [tile,List.mem_cons,List.mem_nil_iff,or_false] at h; rcases h with rfl|rfl <;> simp [BankWordAction.valid]
  intro op mem
  exact (List.mem_append.mp mem).elim (head op) (rest B op)

private theorem paintExec {w : ℕ} (start : ℕ) (large : 32 ≤ start) (v : BitVec w) (count : ℕ) :
    ∀ (i : ℕ) (m : ℕ → BitVec w), m 4=BitVec.ofNat w (start+2*i) → m 2=v → m 12=BitVec.ofNat w 2 →
    (∀j<count,start+2*(i+j)<2^w) →
    let d := BankWordAction.execute (paint count) m
    (∀j<count,d (start+2*(i+j))=v) ∧ (∀a,a≠4 → (∀j<count,a≠start+2*(i+j)) → d a=m a) := by
  induction count with
  | zero =>
    intro i m _ _ _ _
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => rfl⟩
  | succ n ih =>
    intro i m ptr val stepSize bounds
    let pos := start+2*i
    let off := start+2*(i+1)
    let m0 := Function.update m pos v
    let m1 := Function.update m0 4 (BitVec.ofNat w off)
    have fits : pos<2^w := by simpa [pos] using bounds 0 (by omega)
    have big : 32 ≤ pos := by dsimp [pos]; omega
    have pointer : (m 4).toNat=pos := by rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    have tileRun : BankWordAction.execute tile m=m1 := by
      have first : (BankWordAction.store 4 2).applyMem m=m0 := by change Function.update m (m 4).toNat (m 2)=_; rw [pointer,val]
      change (BankWordAction.add 4 4 12).applyMem ((BankWordAction.store 4 2).applyMem m)=_
      rw [first]
      change Function.update m0 4 (m0 4+m0 12)=_
      have p4 : m0 4=m 4 := Function.update_of_ne (by omega : 4≠pos) _ _
      have p12 : m0 12=m 12 := Function.update_of_ne (by omega : 12≠pos) _ _
      rw [p4,p12,ptr,stepSize,BitVec.ofNat_add_ofNat]
      have addr : start+2*i+2=off := by dsimp [off]; omega
      rw [addr]
    have m4 : m1 4=BitVec.ofNat w off := Function.update_self ..
    have m2 : m1 2=v := by simpa [m1,m0,Function.update_of_ne (by omega : 2≠pos)] using val
    have m12 : m1 12=BitVec.ofNat w 2 := by simpa [m1,m0,Function.update_of_ne (by omega : 12≠pos)] using stepSize
    have bnd (j : ℕ) (hj : j<n) : start+2*(i+1+j)<2^w := by
      have := bounds (j+1) (by omega); omega
    have tail := ih (i+1) m1 m4 m2 m12 bnd
    have all : BankWordAction.execute (paint (n+1)) m=BankWordAction.execute (paint n) m1 := by
      change List.foldl _ m (tile++paint n)=_; rw [List.foldl_append]; exact congrArg (BankWordAction.execute (paint n)) tileRun
    dsimp only; rw [all]
    constructor
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,tail.2 _ (by omega) (by intro j hj; omega)]
        change m1 pos=v; simp [m1,m0,Function.update_of_ne (by omega : pos≠4)]
      | succ j =>
        have eq : i+(j+1)=i+1+j := by omega
        rw [eq]; exact tail.1 j (by omega)
    · intro a a4 diff
      have aPos : a≠pos := by simpa [pos] using diff 0 (by omega)
      have off' (j : ℕ) (hj : j<n) : a≠start+2*(i+1+j) := by
        have := diff (j+1) (by omega); omega
      rw [tail.2 a a4 off']
      simp [m1,m0,Function.update_of_ne a4,Function.update_of_ne aPos]
private theorem head_eff {w} (R B n : ℕ) (m : ℕ → BitVec w)
    (lastRow : m (last R B)=BitVec.ofNat w n) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let t := BankWordAction.execute (headOps R B) m
    t 4=BitVec.ofNat w (F n (sharedCacheField B 0)) ∧ t 2=0 ∧ t 12=BitVec.ofNat w 2 ∧
    ∀ a, a∉({0,2,4,12,14,18} : Finset ℕ) → t a=m a := by
  let l := last R B
  have large : 32 ≤ last R B := by simp [last,packedPageField,sharedBankBase];omega
  have l0 : last R B ≠ 0 := by omega
  have l14 : last R B ≠ 14 := by omega
  have coord : packedPageField (sharedBankBase R B) (sharedBankStride B) 0 (sharedCacheField B 0)+n*(2*sharedBankStride B)=
      packedPageField (sharedBankBase R B) (sharedBankStride B) n (sharedCacheField B 0) := by unfold packedPageField;ring
  dsimp only
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl,Function.update_of_ne l14,
      Function.update_of_ne l0,lastRow,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,coord]
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl]
  constructor
  · simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl]
  intro a ha
  simp at ha
  simp [BankWordAction.execute,headOps,BankWordAction.applyMem,List.foldl,Function.update_of_ne,ha]
theorem result (hops : NativeWordActionsSpec) : LastBankCacheClearSpec := by
  intro R B e w n P ω s;dsimp only;intro hb pc installed row fit
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let a := F n (sharedCacheField B 0)
  let m := BankWordAction.execute (headOps R B) s.mem
  let out := BankWordAction.execute (paint B) m
  have ⟨ptr,value,stepSize,hframe⟩ := head_eff R B n s.mem row
  have big : 32 ≤ a := by dsimp [a,F,sharedBankBase,packedPageField]; omega
  have coord (j : ℕ) : a+2*j=F n (sharedCacheField B j) := by dsimp [a,F,packedPageField,sharedCacheField]; ring
  have range (j : ℕ) (hj : j<B) : a+2*(0+j)<2^w := by
    rw [Nat.zero_add,coord];apply fieldBound fit (by omega)
    dsimp [sharedBankStride,sharedCacheField]; omega
  have paintResult := paintExec a big (0:BitVec w) B 0 m (by simpa using ptr) value stepSize range
  simp only [Nat.zero_add] at paintResult
  obtain ⟨lane,keep⟩ := paintResult
  have outs : BankWordAction.execute (clearOps R B) s.mem=out := by
    change List.foldl _ s.mem (headOps R B++paint B)=_; rw [List.foldl_append]; rfl
  have equal := shape R B e
  have link : PackedCodeAt P e (BankWordAction.code (clearOps R B)) := equal ▸ installed
  have len : (BankWordAction.code (clearOps R B)).length=(clearLastCaches R B).size := by rw [←equal,(clearLastCaches R B).length]
  have result := hops (clearOps R B) (valid R B) P e w ω s pc link
  rw [len,outs] at result
  obtain ⟨endMem,clock⟩ := result
  rw [endMem]
  refine ⟨fun b hb => ?_,?_,clock⟩
  · change out (F n (sharedCacheField B b))=_;rw [←coord];exact lane b hb
  intro z hz avoid
  have z4 : z≠4 := by intro eq; apply hz;simp [eq]
  exact (keep z z4 (fun j hj => by rw [coord];exact avoid j hj)).trans (hframe z hz)

end BankEraseProof.Clear

namespace BankEraseProof.Compact

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega


private theorem coordinate (base stride f j : ℕ) :
    packedPageField base stride 0 f+2*stride*j=packedPageField base stride j f := by
  unfold packedPageField; ring

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem disjointFields {base stride i j f g : ℕ} (hf : f < stride) (hg : g < stride) (different : f≠g) :
    packedPageField base stride i f≠packedPageField base stride j g := by
  intro eq
  have small : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
  have z := congrArg (·%stride) small
  exact different (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using z)

private theorem row_disjoint {base stride m i j : ℕ} (hm : m ≤ stride) (hij : i< j) :
    packedPageField base stride i 0 + 2*m ≤ packedPageField base stride j 0 := by
  have h := Nat.mul_le_mul_left stride (show i+1≤ j by omega)
  unfold packedPageField
  nlinarith only [h,hm]

private theorem at_row {base stride m i j f : ℕ} (hm : m ≤ stride) (hf : f < m) :
    inPage (packedPageField base stride i f) (packedPageField base stride j 0) m ↔ i=j := by
  have eq : packedPageField base stride i f=packedPageField base stride i 0+2*f := by simp [packedPageField]
  rw [eq]
  constructor
  · intro ⟨_,lo,hi⟩
    rcases lt_trichotomy i j with h|h|h
    · have h' := row_disjoint (base:=base) hm h
      omega
    · exact h
    · have h' := row_disjoint (base:=base) hm h
      omega
  · rintro rfl
    unfold inPage
    refine ⟨by simp [packedPageField,Nat.add_mod],by omega,by omega⟩

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private def prepOps (R B : ℕ) : List BankWordAction :=
  [.literal 16 (2*sharedBankStride B),.mul 18 (last R B) 16,.mul 14 (row R B) 16,
   .literal 12 (2*sharedBankBase R B),.add 2 18 12,.add 4 14 12,.literal 16 (8*B),
   .add 18 2 16,.load 10 18,.copy 12 (bucket R B),.literal 6 2,.sub 8 8 8]
private def copyOps : ℕ → List BankWordAction
  | 0 => [.store 10 14,.store 12 8]
  | t+1 => [.load 0 2,.store 4 0,.store 2 8,.add 2 2 6,.add 4 4 6]++copyOps t
private theorem copy_code (n : ℕ) : BankWordAction.code (copyOps n)=relocatePageBlock n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyOps,BankWordAction.code,List.flatMap_append,relocatePageBlock]
    exact congrArg (fun L => [.load 0 2,.store 4 0,.store 2 8,.add 2 2 6,.add 4 4 6]++L) ih
private theorem link_eq (R B e : ℕ) :
    (compact R B).emit e=BankWordAction.code (prepOps R B) ++ relocatePageBlock (4*B+1) := by
  simp [compact,RelocatableBankBlock.chain,RelocatableBankBlock.seq,RelocatableBankBlock.simple,
    RelocatableBankBlock.literal,prepOps,BankWordAction.code,BankWordAction.emit,List.append_assoc]
private theorem valid_copy (n : ℕ) : ∀ a∈copyOps n,a.valid := by
  induction n with
  | zero => simp [copyOps,BankWordAction.valid]
  | succ n ih => intro a ha;simp only [copyOps,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
                 rcases ha with (rfl|rfl|rfl|rfl|rfl)|h <;> first | trivial | exact ih _ h
private theorem valid_prep (R B : ℕ) : ∀ a∈prepOps R B,a.valid := by
  intro a ha
  simp only [prepOps,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [BankWordAction.valid]
private theorem prep_mem {w} (R B n i : ℕ) (m : ℕ → BitVec w) (hb : 0< B) (le : i≤ n)
    (fit : bankFits (sharedBankGuard R B) w n)
    (old : m (last R B)=BitVec.ofNat w n) (dst : m (row R B)=BitVec.ofNat w i) :
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    let t := BankWordAction.execute (prepOps R B) m
    t 2=BitVec.ofNat w (F n 0) ∧ t 4=BitVec.ofNat w (F i 0) ∧
    t 6=BitVec.ofNat w 2 ∧ t 8=0 ∧ t 10=m (F n (4*B)) ∧ t 12=m (bucket R B) ∧
    t 14=BitVec.ofNat w (2*sharedBankStride B*i) ∧
    ∀a, a∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) → t a=m a := by
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  have bound : F n (4*B)<2^w := fieldBound fit (by omega) (by dsimp [sharedBankStride];omega)
  have ex (j : ℕ) : j*(2*sharedBankStride B)+2*sharedBankBase R B=F j 0 := by dsimp [F,packedPageField];ring
  have eh : F n 0+8*B=F n (4*B) := by dsimp [F,packedPageField];ring
  have eo : i*(2*sharedBankStride B)=2*sharedBankStride B*i := Nat.mul_comm ..
  have big (j f : ℕ) : 32 ≤ F j f := by dsimp [F,packedPageField,sharedBankBase];omega
  have b1 : 32 ≤ last R B := big _ _
  have b2 : 32 ≤ row R B := big _ _
  have b3 : 32 ≤ bucket R B := big _ _
  have b4 := big n (4*B)
  have notTemp (j r : ℕ) (hj : 32 ≤ j) (hr : r<32) : j≠r := by omega
  dsimp only
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_of_ne (notTemp _ _ b1 (by decide : 16<32)),
      Function.update_of_ne (notTemp _ _ b1 (by decide : 0<32)),old,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show row R B≠0 by omega,show row R B≠16 by omega,
      show row R B≠18 by omega,dst,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show last R B≠0 by omega,show last R B≠16 by omega,
      old,BitVec.ofNat_add_ofNat,BitVec.ofNat_mul_ofNat,ex,eh,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
      show F n (4*B)≠0 by omega,show F n (4*B)≠2 by omega,show F n (4*B)≠4 by omega,show F n (4*B)≠12 by omega,
      show F n (4*B)≠14 by omega,show F n (4*B)≠16 by omega,show F n (4*B)≠18 by omega];rfl
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show bucket R B≠0 by omega,show bucket R B≠2 by omega,
      show bucket R B≠4 by omega,show bucket R B≠10 by omega,show bucket R B≠12 by omega,show bucket R B≠14 by omega,
      show bucket R B≠16 by omega,show bucket R B≠18 by omega]
  constructor
  · simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_apply,show row R B≠0 by omega,show row R B≠16 by omega,
      show row R B≠18 by omega,dst,BitVec.ofNat_mul_ofNat,eo]
  intro a ha;simp at ha
  simp [prepOps,BankWordAction.execute,BankWordAction.applyMem,Function.update_of_ne,ha]
private theorem copy_len (m : ℕ) : (relocatePageBlock m).length=5*m+2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [relocatePageBlock,ih];omega
private theorem in_iff (base stride j n f m : ℕ) (hm : m≤ stride) (h : f< stride) :
    inPage (packedPageField base stride j f) (packedPageField base stride n 0) m ↔ j=n ∧ f< m := by
  by_cases small : f< m
  · simp [at_row hm small,small]
  · have notIn : ¬inPage (packedPageField base stride j f) (packedPageField base stride n 0) m := by
      intro hx
      have wide : inPage (packedPageField base stride j f) (packedPageField base stride n 0) stride :=
        ⟨hx.1,hx.2.1,by have := hx.2.2;omega⟩
      obtain rfl := (at_row le_rfl h).mp wide
      unfold inPage packedPageField at hx
      omega
    simp [small,notIn]
theorem result (hops : NativeWordActionsSpec) (move : RelocatePageSpec) : InstalledBankCompactionSpec := by
  intro R B e w n i P ω s;dsimp only;intro hb ip limit fit pc link ls rs nodd iodd
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let m := 4*B+1
  let src := F n 0
  let dst := F i 0
  let moved := (s.mem (F n (4*B))).toNat
  let retired := (s.mem (bucket R B)).toNat
  let h := (BankWordAction.code (prepOps R B)).length
  let mid := run P ω s h
  let t := (compact R B).size
  have shape := link_eq R B e
  have both := link
  rw [shape] at both
  have head := hops (prepOps R B) (valid_prep R B) P e w ω s pc (leftCode both)
  have lengthEq : t=h+(5*m+2) := by
    change (compact R B).size=_
    rw [←(compact R B).length e,shape,List.length_append,copy_len]
  have midpc : mid.pc=e+h := head.2 _ le_rfl
  have midmem : mid.mem=BankWordAction.execute (prepOps R B) s.mem := head.1
  have ready := prep_mem R B n i s.mem hb limit fit ls rs
  rw [←midmem] at ready
  obtain ⟨r2,r4,r6,r8,r10,r12,r14,frame⟩ := ready
  have large (j g : ℕ) : 32 ≤ F j g := by dsimp [F,sharedBankBase,packedPageField];omega
  have mfit : m ≤ sharedBankStride B := by dsimp [m,sharedBankStride];omega
  have compatible : src=dst ∨ src+2*m≤ dst ∨ dst+2*m≤ src := by
    by_cases same : i=n
    · exact Or.inl (by simp [src,dst,same])
    · exact Or.inr (Or.inr (row_disjoint mfit (by omega : i< n)))
  have bounds (j : ℕ) (hj : j< m) : src+2*j<2^w ∧ dst+2*j<2^w := by
    have B1 : F n j < 2^w := fieldBound fit (by omega) (by omega)
    have B2 : F i j < 2^w := fieldBound fit (by omega) (by omega)
    simpa [src,dst,F,packedPageField] using And.intro B1 B2
  have tail : PackedCodeAt P (e+h) (relocatePageBlock m) := rightCode both
  have seg := move P (e+h) m (fun j hj => tail j (by rw [copy_len];exact hj)) w ω mid src dst moved retired midpc r2 r4 r6 r8
    (congrArg BitVec.toNat r10) (congrArg BitVec.toNat r12) nodd iodd (by have := large n 0;dsimp [src];omega)
    (by have := large i 0;dsimp [dst];omega) (by simp [src,F,packedPageField]) (by simp [dst,F,packedPageField]) compatible bounds
  dsimp only at seg
  obtain ⟨_,_,_,raw,_⟩ := seg
  have clocks : ∀u≤ t,(run P ω s u).pc=e+u := by
    let ops := prepOps R B ++ copyOps m
    have represent : BankWordAction.code ops=(compact R B).emit e := by
      rw [shape,←copy_code m];simp [ops,BankWordAction.code,List.flatMap_append]
    have valid : ∀ x∈ops,x.valid := by
      intro x hx; exact (List.mem_append.mp hx).elim (valid_prep R B x) (valid_copy m x)
    have ans := (hops ops valid P e w ω s pc (represent.symm ▸ link)).2
    simpa only [represent,(compact R B).length] using ans
  refine ⟨?_,?_,?_,clocks⟩
  · intro a odd
    have outside (z : ℕ) : ¬inPage a z m := fun q => by have := q.1;omega
    have away : a∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) := by simp;omega
    change (run P ω s t).mem a=_
    rw [lengthEq,forward,raw a (by omega) (by omega) (by omega)]
    simp only [relocatedRead,if_neg (outside _),r14,frame _ away];rfl
  · intro j f hf
    let a := F j f
    have even : a%2=0 := by simp [a,F,packedPageField,Nat.add_mod]
    have big := large j f
    have hr : a≠retired := by have ro : retired%2=1 := iodd;omega
    have hm : a≠moved := by have mo : moved%2=1 := nodd;omega
    have away (x : ℕ) (lo : 32≤ x) : x∉({0,2,4,6,8,10,12,14,16,18} : Finset ℕ) := by simp;omega
    change (run P ω s t).mem (F j f)=_
    rw [lengthEq,forward,raw _ (by omega) (by omega) (by omega),relocatedRead,if_neg hr,if_neg hm]
    have sl : inPage a src m ↔ j=n ∧ f< m := in_iff _ _ _ _ _ _ mfit hf
    have dl : inPage a dst m ↔ j=i ∧ f< m := in_iff _ _ _ _ _ _ mfit hf
    change (if inPage a src m then _ else if inPage a dst m then _ else _) = _
    simp only [sl,dl]
    by_cases lo : f≤4*B
    · have low : f< m := by dsimp [m];omega
      simp only [low,and_true,if_pos lo]
      by_cases last : j=n
      · simp [last]
      by_cases dest : j=i
      · subst j
        have addr : src+(F i f-dst)=F n f := by simp [src,dst,F,packedPageField]
        simp [last,a,addr,frame _ (away _ (large n f))];rfl
      · simp [last,dest,frame _ (away _ big),a];rfl
    · have high : ¬f< m := by dsimp [m];omega
      simp [high,lo,frame _ (away _ big),a];rfl
  · intro a lo even avoid
    have gone (u : ℕ) (up : 0< u) : ¬inPage a (F u 0) m := by
      rintro ⟨_,start,finish⟩
      let g := (a-F u 0)/2
      have ev : F u 0%2=0 := by simp [F,packedPageField,Nat.add_mod]
      have gf : g≤4*B := by dsimp [g,m] at *;omega
      have eq : a=F u g := by
        have d : F u g=F u 0+2*g := by simp [F,packedPageField]
        rw [d];dsimp [g];omega
      exact avoid u up g gf eq
    have ro : retired%2=1 := iodd
    have mo : moved%2=1 := nodd
    change (run P ω s t).mem a=_
    rw [lengthEq,forward,raw a (by omega) (by omega) (by omega),relocatedRead,if_neg (by omega : a≠retired),
      if_neg (by omega : a≠moved),if_neg (gone n (by omega)),if_neg (gone i ip)]
    exact frame a (by simp;omega)

end BankEraseProof.Compact

namespace BankEraseProof.Tail

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem keyWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b< B) (pos : 0< j) (le : j ≤ pages.length) :
    sharedLaneWord B pages cells cache j (4*b+2)=BitVec.ofNat w (sharedRowKeys cells pages b j) := by
  have look : j-1< pages.length := by omega
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ pages.length< j))]
  simp [sharedRowKeys,show 4*b+2<4*B by omega,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,
    List.getElem?_eq_getElem look,show j≠0 by omega]
private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b< B) (pos : 0< j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length< j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length< j by omega]

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0< j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

private abbrev F (R B : ℕ) := packedPageField (sharedBankBase R B) (sharedBankStride B)
private def Guarded (R B a : ℕ) :=
  28≤ a ∧ a%2=0 ∧ ∀ j,0< j → ∀f,f< sharedBankStride B → a≠F R B j f
private structure View {w} (R B : ℕ) (s : Config w) (odd : ℕ → BitVec w) (raw : ℕ → ℕ → BitVec w)
    (other : ℕ → BitVec w) : Prop where
  directory : ∀a,a%2=1 → s.mem a=odd a
  arena : ∀j,0< j → ∀f,f< sharedBankStride B → s.mem (F R B j f)=raw j f
  keep : ∀a,Guarded R B a → s.mem a=other a
private theorem evenF (R B j f : ℕ) : F R B j f%2=0 := by simp [F,packedPageField]
private theorem bigF (R B j f : ℕ) : 32 ≤ F R B j f := by dsimp [F,packedPageField,sharedBankBase];omega
private theorem guard30 (R B : ℕ) : Guarded R B 30 :=
  ⟨by decide,by decide,fun j _ f _ => by have := bigF R B j f;omega⟩
private theorem guard0 (R B f : ℕ) (hf : f< sharedBankStride B) : Guarded R B (F R B 0 f) :=
  ⟨by have := bigF R B 0 f;omega,evenF ..,fun j pos g hg eq => by have := ((sameField hf hg).mp eq).1;omega⟩
private theorem outsideRepair (a : ℕ) (h : 28≤ a ∨ a%2=1) : a∉installedRepairTemps := by
  simp [installedRepairTemps];omega
private theorem outsideClear (a : ℕ) (h : 28≤ a ∨ a%2=1) : a∉({0,2,4,12,14,18} : Finset ℕ) := by simp;omega
private theorem dropFit {R B w n m} (fit : bankFits (sharedBankGuard R B) w n) (le : m≤ n) :
    bankFits (sharedBankGuard R B) w m := by
  unfold bankFits at fit ⊢
  exact lt_of_le_of_lt (by gcongr) fit
private theorem refresh_bound (n hi : ℕ) (keys h : ℕ → ℕ) (i : ℕ) (ile : i≤ n)
    (kb : ∀j,0< j → j≤ n → keys j< hi) (cb : ∀j,0< j → j≤ n → h j< hi) :
    ∀j,0< j → j≤ n → refreshTournament n keys h i j< hi := by
  induction i using Nat.strong_induction_on generalizing h with
  | h i ih =>
    by_cases zero : i=0
    · simpa [zero,refreshTournament,tournamentPath] using cb
    · have step : refreshTournament n keys h i =
          refreshTournament n keys (Function.update h i (bankNodeMin n keys h i)) (i/2) := by
        unfold refreshTournament;rw [tournamentPath,dif_neg zero];rfl
      rw [step];apply ih _ (by omega) _ (by omega)
      intro j pos le;by_cases eq : j=i
      · subst j;rw [Function.update_self]
        exact lt_of_le_of_lt (min_le_left ..) (kb _ pos le)
      · rw [Function.update_of_ne eq];exact cb j pos le
private theorem key_bound {w} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (b j : ℕ)
    (room : ∀ a∈cells.support,a.2<2^w) : sharedRowKeys cells pages b j<2^w := by
  have pos := Nat.two_pow_pos w
  unfold sharedRowKeys
  split
  · omega
  split
  · omega
  · rename_i q h
    unfold bankPageMinimum;dsimp only
    split
    · rename_i h;exact room _ (Finsupp.mem_support_iff.mpr h)
    split
    · rename_i h;exact room _ (Finsupp.mem_support_iff.mpr h)
    · omega
private def Pass {w} (P : Program) (ω : ℕ → BitVec w) (x : RelocatableBankBlock) (extra : ℕ)
    (A Q : Config w → Prop) : Prop :=
  ∀ e s, s.pc=e → PackedCodeAt P e (x.emit e) → A s → ∃ t, t≤ x.size+extra ∧
    (run P ω s t).pc=e+x.size ∧ Q (run P ω s t) ∧ ∀u< t,e≤(run P ω s u).pc ∧ (run P ω s u).pc< e+x.size
private theorem pass_seq {w P} {ω : ℕ → BitVec w} {x y : RelocatableBankBlock} {c d A Q S}
    (p : Pass P ω x c A Q) (q : Pass P ω y d Q S) : Pass P ω (x.seq y) (c+d) A S := by
  intro e s pc link a
  change PackedCodeAt P e (x.emit e++y.emit (e+x.size)) at link
  have l := leftCode link
  have r := rightCode link
  rw [x.length] at r
  obtain ⟨u,ux,up,uq,us⟩ := p _ _ pc l a
  obtain ⟨v,vy,vp,vs,vt⟩ := q _ _ up r uq
  change ∃ t,t ≤ x.size+y.size+(c+d) ∧ _ ∧ _ ∧ ∀ z< t,e≤(run P ω s z).pc ∧ (run P ω s z).pc< e+(x.size+y.size)
  refine ⟨u+v,by omega,?_,?_,?_⟩
  · rw [forward];change _=e+(x.size+y.size);omega
  · rw [forward];exact vs
  · intro j lj
    by_cases left : j< u
    · obtain ⟨l,r⟩ := us j left;omega
    · have eq : j=u+(j-u) := by omega
      obtain ⟨l,r⟩ := vt (j-u) (by omega)
      rw [eq,forward];omega
private theorem pass_pad {w P} {ω : ℕ → BitVec w} {x c d A Q} (p : Pass P ω x c A Q) (le : c≤ d) :
    Pass P ω x d A Q := by
  intro e s pc link pre
  obtain ⟨t,cost,out⟩ := p e s pc link pre
  exact ⟨t,by omega,out⟩
private theorem pass_end {w P} {ω : ℕ → BitVec w} (A : Config w → Prop) :
    Pass P ω (RelocatableBankBlock.simple []) 0 A A := by
  intro e s pc _ a;exact ⟨0,by simp,(by change s.pc=e+0;omega),a,by simp⟩
private theorem pass_straight {w P} {ω : ℕ → BitVec w} {x : RelocatableBankBlock} {A Q : Config w → Prop}
    (runIt : ∀ e s,s.pc=e → PackedCodeAt P e (x.emit e) → A s →
      Q (run P ω s x.size) ∧ ∀ u≤ x.size,(run P ω s u).pc=e+u) : Pass P ω x 0 A Q := by
  intro e s pc link a
  obtain ⟨post,clock⟩ := runIt e s pc link a
  exact ⟨x.size,by omega,clock _ le_rfl,post,fun u lim => by rw [clock _ (by omega)];omega⟩
private theorem repair_pass {w} (R B src n i : ℕ) (P : Program) (ω : ℕ → BitVec w)
    (keys cache : ℕ → ℕ → ℕ) (odd U : ℕ → BitVec w) (raw : ℕ → ℕ → BitVec w)
    (hi : 2≤ w) (le : i≤ n) (fit : bankFits (sharedBankGuard R B) w n)
    (srcGuard : Guarded R B src) (srcWord : U src=BitVec.ofNat w i)
    (kb : ∀ b< B, ∀ j, 0< j → j≤ n → keys b j<2^w ∧ cache b j<2^w ∧ raw j (4*b+2)=BitVec.ofNat w (keys b j))
    (cb : ∀ b< B, ∀ j, 0< j → raw j (sharedCacheField B b)=tournamentCacheWord w n (cache b) j)
    (repairAllOk : InstalledBankRepairAllSpec) :
    Pass P ω (repairAll R B src) (B*(29*(tournamentPath i).length+2))
      (fun s => View R B s odd raw U) (fun d => View R B d odd (fun j f => if 0< j ∧ 4*B< f then
        tournamentCacheWord w n (refreshTournament n (keys (f-(4*B+1))) (cache (f-(4*B+1))) i) j else raw j f) U) := by
  intro e s pc link pre
  have fh (b : ℕ) (hb : b< B) : sharedCacheField B b< sharedBankStride B := by dsimp [sharedCacheField,sharedBankStride];omega
  have sb := srcGuard.2.2
  obtain ⟨t,cost,exit,val,frame,internal⟩ := repairAllOk R B src e w P ω s n i keys cache hi le fit pc
    ((pre.keep _ srcGuard).trans srcWord) (outsideRepair _ (Or.inl srcGuard.1))
    (fun b hb j hj => sb j (pathPositive i j hj) _ (fh b hb)) link
    (fun b hb j jp jl => ⟨(kb b hb j jp jl).1,(kb b hb j jp jl).2.1,
      (pre.arena j jp _ (by dsimp [sharedBankStride];omega)).trans (kb b hb j jp jl).2.2⟩)
    (fun b hb j jp => (pre.arena j jp _ (fh b hb)).trans (cb b hb j jp))
  refine ⟨t,cost,exit,⟨?_,?_,?_⟩,internal⟩
  · intro a aodd
    exact (frame a (outsideRepair _ (Or.inr aodd)) (fun b _ j _ => by change a≠F R B j (sharedCacheField B b);have := evenF R B j (sharedCacheField B b);omega)).trans (pre.directory a aodd)
  · intro j jp f hf
    by_cases sc : 4*B< f
    · let b := f-(4*B+1)
      have bf : b< B := by dsimp [b,sharedBankStride] at *;omega
      have fe : f=sharedCacheField B b := by dsimp [sharedCacheField,b];omega
      rw [if_pos ⟨jp,sc⟩];change (run P ω s t).mem (F R B j f)=tournamentCacheWord w n (refreshTournament n (keys b) (cache b) i) j
      rw [fe];exact val b bf j jp
    · rw [if_neg (by simp [sc])]
      apply Eq.trans (frame _ (outsideRepair _ (Or.inl (by have := bigF R B j f;omega))) ?_) (pre.arena _ jp _ hf)
      intro b hb r hr eq
      have eqf := ((sameField hf (fh _ hb)).mp eq).2
      dsimp [sharedCacheField] at eqf;omega
  · intro a ag
    exact (frame a (outsideRepair _ (Or.inl ag.1)) (fun b hb j hj => ag.2.2 j (pathPositive i j hj) _ (fh b hb))).trans (pre.keep a ag)
private theorem clear_pass {w} (R B n : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (hb : 0< B) (np : 0< n) (fit : bankFits (sharedBankGuard R B) w n)
    (mark : U (last R B)=BitVec.ofNat w n) (clear : LastBankCacheClearSpec) :
    Pass P ω (clearLastCaches R B) 0 (fun s => View R B s odd raw U) (fun d => View R B d odd
      (fun j f => if j=n ∧ 4*B< f then 0 else raw j f) U) := by
  apply pass_straight
  intro e s pc link pre
  have lg : Guarded R B (last R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have ⟨cleared,frame,clock⟩ := clear R B e w n P ω s hb pc link ((pre.keep _ lg).trans mark) fit
  refine ⟨⟨?_,?_,?_⟩,clock⟩
  · intro a aodd
    apply Eq.trans (frame a (outsideClear _ (Or.inr aodd)) ?_) (pre.directory a aodd)
    intro b _;change a≠F R B n (sharedCacheField B b);have := evenF R B n (sharedCacheField B b);omega
  · intro j jp f hf
    by_cases hit : j=n ∧ 4*B< f
    · let b := f-(4*B+1)
      have bf : b< B := by dsimp [b,sharedBankStride] at *;omega
      have fe : f=sharedCacheField B b := by dsimp [sharedCacheField,b];omega
      rw [if_pos hit,hit.1,fe];exact cleared b bf
    · rw [if_neg hit]
      apply Eq.trans (frame _ (outsideClear _ (Or.inl (by have := bigF R B j f;omega))) ?_) (pre.arena _ jp _ hf)
      intro b hb eq
      obtain ⟨je,fe⟩ := (sameField hf (show sharedCacheField B b< sharedBankStride B by dsimp [sharedCacheField,sharedBankStride];omega)).mp eq
      dsimp [sharedCacheField] at fe;omega
  · intro a ag
    exact (frame a (outsideClear _ (Or.inl ag.1)) (fun b hb => ag.2.2 n np _ (by dsimp [sharedCacheField,sharedBankStride];omega))).trans (pre.keep a ag)
private theorem compact_pass {w} (R B n i : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (hb : 0< B) (ip : 0< i) (le : i≤ n) (fit : bankFits (sharedBankGuard R B) w n)
    (l : U (last R B)=BitVec.ofNat w n) (r : U (row R B)=BitVec.ofNat w i)
    (mo : (raw n (4*B)).toNat%2=1) (ro : (U (bucket R B)).toNat%2=1) (compactOk : InstalledBankCompactionSpec) :
    Pass P ω (compact R B) 0 (fun s => View R B s odd raw U) (fun d => View R B d
      (fun a => if a=(U (bucket R B)).toNat then 0 else if a=(raw n (4*B)).toNat then BitVec.ofNat w (2*sharedBankStride B*i) else odd a)
      (fun j f => if f≤4*B then if j=n then 0 else if j=i then raw n f else raw j f else raw j f) U) := by
  apply pass_straight;intro e s pc link pre
  have lg : Guarded R B (last R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have rg : Guarded R B (row R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have bg : Guarded R B (bucket R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have header := pre.arena n (by omega) (4*B) (by dsimp [sharedBankStride];omega)
  have bkt := pre.keep _ bg
  obtain ⟨dir,arena,frame,clock⟩ := compactOk R B e w n i P ω s hb ip le fit pc link
    ((pre.keep _ lg).trans l) ((pre.keep _ rg).trans r) (header ▸ mo) (bkt ▸ ro)
  refine ⟨⟨?_,?_,?_⟩,clock⟩
  · intro a ao;simpa only [header,bkt,pre.directory a ao] using dir a ao
  · intro j jp f hf;simpa only [pre.arena j jp f hf,pre.arena n (by omega) f hf] using arena j f hf
  · intro a ag
    exact (frame a ag.1 ag.2.1 (fun j jp f hf => ag.2.2 j jp f (by dsimp [sharedBankStride];omega))).trans (pre.keep a ag)
private theorem use_view {w R B} {d s : Config w} {odd raw U} (v : View R B s odd raw U) (same : d.mem=s.mem) :
    View R B d odd raw U := ⟨fun a ao => same ▸ v.directory a ao,fun j jp f hf => same ▸ v.arena j jp f hf,fun a ag => same ▸ v.keep a ag⟩
private theorem assignSmall {w R B} {s : Config w} {odd raw U} (v : View R B s odd raw U)
    (r : ℕ) (x : BitVec w) (lo : r<28) (ev : r%2=0) : View R B (s.assign r x) odd raw U := by
  refine ⟨?_,?_,?_⟩
  · intro a ao;exact (Function.update_of_ne (by omega : a≠r) ..).trans (v.directory a ao)
  · intro j jp f hf;exact (Function.update_of_ne (by have := bigF R B j f;omega : F R B j f≠r) ..).trans (v.arena j jp f hf)
  · intro a ag;exact (Function.update_of_ne (by have := ag.1;omega : a≠r) ..).trans (v.keep a ag)
private theorem assignGuard {w R B} {s : Config w} {odd raw U} (v : View R B s odd raw U)
    (r : ℕ) (x : BitVec w) (g : Guarded R B r) : View R B (s.assign r x) odd raw (Function.update U r x) := by
  refine ⟨?_,?_,?_⟩
  · intro a ao;exact (Function.update_of_ne (by have := g.2.1;omega : a≠r) ..).trans (v.directory a ao)
  · intro j jp f hf;exact (Function.update_of_ne (g.2.2 _ jp _ hf).symm ..).trans (v.arena j jp f hf)
  · intro a ag;by_cases eq : a=r
    · subst a;simp [Config.assign]
    · simp [Config.assign,Function.update_of_ne eq,v.keep _ ag]
private def decBlock (R B : ℕ) := RelocatableBankBlock.simple [wordCopy (last R B) 30,.one 0,.sub 30 30 0]
private def decMap {w} (R B n : ℕ) (U : ℕ → BitVec w) := Function.update (Function.update U (last R B) (BitVec.ofNat w n)) 30 (BitVec.ofNat w (n-1))
private theorem dec_pass {w} (R B n : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (np : 0< n) (wf : 1<2^w) (word : U 30=BitVec.ofNat w n) :
    Pass P ω (decBlock R B) 0 (fun s => View R B s odd raw U)
      (fun s => View R B s odd raw (decMap R B n U)) := by
  apply pass_straight;intro e s pc link pre
  let l := last R B
  have lg : Guarded R B l := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have big : 32 ≤ l := bigF _ _ _ _
  let u := s.assign l (BitVec.ofNat w n)
  let v := u.assign 0 1
  let z := v.assign 30 (BitVec.ofNat w (n-1))
  have a0 : P[e]?=some (wordCopy l 30) := by simpa [decBlock,RelocatableBankBlock.simple] using link 0 (by change 0<3;decide)
  have a1 : P[e+1]?=some (.one 0) := by simpa [decBlock,RelocatableBankBlock.simple] using link 1 (by change 1<3;decide)
  have a2 : P[e+2]?=some (.sub 30 30 0) := by simpa [decBlock,RelocatableBankBlock.simple] using link 2 (by change 2<3;decide)
  have start := (pre.keep 30 (guard30 R B)).trans word
  have r1 : run P ω s 1=u := by change step P ω s=u;simp [step,pc,a0,wordCopy,u,start]
  have pc1 : u.pc=e+1 := by simp [u,Config.assign,pc]
  have r2 : run P ω s 2=v := by change run P ω s (1+1)=v;rw [forward,r1];change step P ω u=v;simp [step,pc1,a1,v]
  have pc2 : v.pc=e+2 := by change u.pc+1=e+2;omega
  have d30 : v.mem 30=BitVec.ofNat w n := by simp [v,u,Config.assign,Function.update_of_ne (by omega : 30≠l),start]
  have vr : v.mem 0=1 := by simp [v,Config.assign]
  have r3 : run P ω s 3=z := by
    change run P ω s (2+1)=z;rw [forward,r2];change step P ω v=z
    simp only [step,pc2,a2,vr,d30,z]
    rw [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_sub_ofNat_of_le _ _ wf (by omega)]
  constructor
  · change View R B (run P ω s 3) _ _ _;rw [r3]
    exact assignGuard (assignSmall (assignGuard pre l _ lg) 0 _ (by decide) (by decide)) 30 _ (guard30 R B)
  · intro j hj;change j≤3 at hj;interval_cases j
    · change s.pc=e+0;omega
    · rw [r1];exact pc1
    · rw [r2];exact pc2
    · rw [r3];change v.pc+1=e+3;omega
private theorem two_pass {w} (R B : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (hops : NativeWordActionsSpec) :
    Pass P ω (RelocatableBankBlock.literal 14 2) 0 (fun s => View R B s odd raw U)
      (fun d => View R B d odd raw U ∧ d.mem 14=BitVec.ofNat w 2) := by
  apply pass_straight;intro e s pc link pre
  let ops := [BankWordAction.literal 14 2]
  have eq : BankWordAction.code ops=packedLiteral 14 2 := by simp [ops,BankWordAction.code,BankWordAction.emit]
  have oks : ∀ a∈ops,a.valid := by simp [ops,BankWordAction.valid]
  have r := hops ops oks P e w ω s pc (eq.symm ▸ link)
  rw [eq] at r
  let d := run P ω s (packedLiteral 14 2).length
  have dm : d.mem=Function.update (Function.update s.mem 0 1) 14 (BitVec.ofNat w 2) := r.1
  refine ⟨⟨?_,?_⟩,r.2⟩
  · exact use_view (assignSmall (assignSmall pre 0 1 (by decide) (by decide)) 14 (BitVec.ofNat w 2) (by decide) (by decide)) dm
  · change d.mem 14=_;rw [dm,Function.update_self]
private def divideBlock (R B : ℕ) := RelocatableBankBlock.simple [.udiv (parent R B) (last R B) 14]
private theorem divide_pass {w} (R B n : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (hb : 0< B) (wf : 2<2^w) (nf : n<2^w) (l : U (last R B)=BitVec.ofNat w n) :
    Pass P ω (divideBlock R B) 0 (fun d => View R B d odd raw U ∧ d.mem 14=BitVec.ofNat w 2)
      (fun d => View R B d odd raw (Function.update U (parent R B) (BitVec.ofNat w (n/2)))) := by
  apply pass_straight;intro e s pc link pre
  have lg : Guarded R B (last R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have pg : Guarded R B (parent R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have lw := (pre.1.keep _ lg).trans l
  have div : (BitVec.ofNat w n).udiv (BitVec.ofNat w 2)=BitVec.ofNat w (n/2) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat w n)/(BitVec.ofNat w 2)).toNat=_
    simp [BitVec.toNat_udiv,Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt wf,Nat.mod_eq_of_lt (by omega : n/2<2^w)]
  have ins : P[e]?=some (.udiv (parent R B) (last R B) 14) := by simpa [divideBlock,RelocatableBankBlock.simple] using link 0 (by change 0<1;decide)
  have ex : run P ω s 1=s.assign (parent R B) (BitVec.ofNat w (n/2)) := by change step P ω s=_;simp only [step,pc,ins,lw,pre.2,div]
  constructor
  · change View R B (run P ω s 1) _ _ _;rw [ex];exact assignGuard pre.1 _ _ pg
  · intro j hj;change j≤1 at hj;interval_cases j
    · change s.pc=e+0;omega
    · rw [ex];simp [Config.assign,pc]
private def cmpBlock (R B : ℕ) := RelocatableBankBlock.simple [.sub 16 30 (row R B)]
private theorem cmp_pass {w} (R B n i : ℕ) (P : Program) (ω : ℕ → BitVec w) (odd U : ℕ → BitVec w)
    (raw : ℕ → ℕ → BitVec w) (hb : 0< B) (ip : 0< i) (le : i≤ n) (wp : 0< w) (lim : n<2^(w-1))
    (size : U 30=BitVec.ofNat w (n-1)) (rowval : U (row R B)=BitVec.ofNat w i) :
    Pass P ω (cmpBlock R B) 0 (fun s => View R B s odd raw U) (fun d => View R B d odd raw U ∧ (d.mem 16).msb=decide (i=n)) := by
  apply pass_straight;intro e s pc link pre
  have full : n<2^w := lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have rg : Guarded R B (row R B) := guard0 _ _ _ (by dsimp [sharedBankStride];omega)
  have up := (pre.keep _ (guard30 R B)).trans size
  have rw' := (pre.keep _ rg).trans rowval
  let v := BitVec.ofNat w (n-1)-BitVec.ofNat w i
  have flag : v.msb=decide (i=n) := by
    by_cases eq : i=n
    · subst i;have nrep : BitVec.ofNat w n=BitVec.ofNat w (n-1)+1 := by rw [show (1:BitVec w)=BitVec.ofNat w 1 from rfl,BitVec.ofNat_add_ofNat];congr 1;omega
      have vv : v= -1 := by dsimp only [v];rw [nrep,←BitVec.sub_sub,BitVec.sub_self,BitVec.zero_sub]
      simp [vv,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes wp]
    · have vv : v=BitVec.ofNat w (n-1-i) := BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
      rw [vv,BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];simp [eq];omega
  have ins : P[e]?=some (.sub 16 30 (row R B)) := by simpa [cmpBlock,RelocatableBankBlock.simple] using link 0 (by change 0<1;decide)
  have ex : run P ω s 1=s.assign 16 v := by change step P ω s=_;simp [step,pc,ins,up,rw',v]
  constructor
  · change View R B (run P ω s 1) _ _ _ ∧ ((run P ω s 1).mem 16).msb=decide (i=n);rw [ex]
    exact ⟨assignSmall pre _ _ (by decide) (by decide),by simpa [Config.assign] using flag⟩
  · intro j hj;change j≤1 at hj;interval_cases j
    · change s.pc=e+0;omega
    · rw [ex];simp [Config.assign,pc]
private theorem branch_pass {w P} {ω : ℕ → BitVec w} (i n : ℕ) (x : RelocatableBankBlock) (c : ℕ)
    (A Q : Config w → Prop) (am : ∀ s d,s.mem=d.mem → A s → A d) (qm : ∀ s d,s.mem=d.mem → Q s → Q d)
    (lastCase : i=n → ∀s,A s → Q s) (moveCase : i≠n → Pass P ω x c A Q) (branches : InstalledBankBranchesSpec) :
    Pass P ω (RelocatableBankBlock.neg 16 (RelocatableBankBlock.simple []) x) c
      (fun s => A s ∧ (s.mem 16).msb=decide (i=n)) Q := by
  intro e s pc link pre
  have ⟨labels,jump⟩ := branches.1 P e 16 _ x w ω s pc link
  obtain ⟨no,skip,yes⟩ := labels
  change P[e+1+x.size]?=some (.jmp (e+1+x.size+1+0)) at skip
  change ∃ t, t≤2+x.size+0+c ∧ _ ∧ _ ∧ ∀ u< t,e≤(run P ω s u).pc ∧ (run P ω s u).pc< e+(2+x.size+0)
  by_cases eq : i=n
  · rw [pre.2,if_pos (by simp [eq])] at jump
    refine ⟨1,by omega,?_,?_,?_⟩
    · rw [jump];change e+1+x.size+1=e+(2+x.size+0);omega
    · exact qm _ _ (by rw [jump]) (lastCase eq s pre.1)
    · intro u hu;obtain rfl : u=0 := by omega
      change e ≤ s.pc ∧ s.pc<_;omega
  · rw [pre.2,if_neg (by simp [eq])] at jump
    let d := run P ω s 1
    have dpc : d.pc=e+1 := by dsimp [d];rw [jump]
    obtain ⟨u,ux,up,uq,us⟩ := moveCase eq _ d dpc no (am _ _ (by dsimp [d];rw [jump]) pre.1)
    let z := run P ω d u
    have jmp : step P ω z={z with pc:=e+1+x.size+1+0} := by change step P ω (run P ω d u)=_;simp [step,up,skip,z]
    have endRun : run P ω s (1+u+1)={z with pc:=e+1+x.size+1+0} := by rw [forward s (1+u) 1,forward s 1 u];exact jmp
    refine ⟨1+u+1,by omega,?_,qm _ _ (by rw [endRun]) uq,?_⟩
    · rw [endRun];change e+1+x.size+1+0=e+(2+x.size+0);omega
    · intro v hv;cases v with
      | zero => change e ≤ s.pc ∧ s.pc<_;omega
      | succ v =>
        rw [show v+1=1+v by omega,forward]
        change e≤(run P ω d v).pc ∧ (run P ω d v).pc<_
        by_cases lt : v< u
        · have hs := us v lt;omega
        · obtain rfl : v=u := by omega
          omega

private theorem cache_eq {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (cache : ℕ → ℕ → ℕ)
    (j f : ℕ) (pos : 0< j) (lo : 4*B< f) (hi : f< sharedBankStride B) :
    sharedLaneWord B pages cells cache j f=tournamentCacheWord w pages.length (cache (f-(4*B+1))) j := by
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,show ¬(j=0 ∨ pages.length< j) by omega,le,
        show ¬ f<4*B by omega,show f≠4*B by omega,show f<5*B+1 from hi]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length< j by omega]
private theorem noncache {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (x y : ℕ → ℕ → ℕ)
    (j f : ℕ) (other : ¬(0< j ∧ 4*B< f)) : sharedLaneWord B pages cells x j f=sharedLaneWord B pages cells y j f := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · simp [sharedLaneWord]
  · have fle : f ≤ 4*B := by omega
    rcases lt_or_eq_of_le fle with lt|rfl <;> simp_all [sharedLaneWord]
private theorem postcache {w B} (pages : List ℕ) (cells : (ℕ×ℕ) →₀ BitVec w) (x y : ℕ → ℕ → ℕ)
    (j f : ℕ) (hf : f< sharedBankStride B) :
    sharedLaneWord B pages cells y j f=if 0< j ∧ 4*B< f then tournamentCacheWord w pages.length (y (f-(4*B+1))) j
      else sharedLaneWord B pages cells x j f := by
  split
  · rename_i h;exact cache_eq pages cells y j f h.1 h.2 hf
  · rename_i h;exact noncache pages cells y x j f h
private theorem pass_adapt {w P} {ω : ℕ → BitVec w} {x c A Q} {A' Q' : Config w → Prop}
    (p : Pass P ω x c A Q) (inp : ∀s,A' s → A s) (out : ∀d,Q d → Q' d) : Pass P ω x c A' Q' := by
  intro e s pc link a
  obtain ⟨t,cost,exit,post,frame⟩ := p _ _ pc link (inp s a)
  exact ⟨t,cost,exit,out _ post,frame⟩
private theorem map_view {w R B} {d : Config w} {odd raw U} (v : View R B d odd raw U) {odd' raw'}
    (dd : ∀a,a%2=1 → odd a=odd' a) (rr : ∀ j,0< j → ∀f,f< sharedBankStride B → raw j f=raw' j f) :
    View R B d odd' raw' U := ⟨fun a ao => (v.directory _ ao).trans (dd _ ao),
      fun j jp f hf => (v.arena _ jp _ hf).trans (rr _ jp _ hf),v.keep⟩
private theorem highSlots {w R B} (s : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (wf : 1<2^w) (m : ℕ) (hm : m∈st.pages) : m%2=1 ∧ m<2^w := by
  have mem := List.mem_toFinset.mpr hm
  rw [st.live.2] at mem
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
  exact ⟨slot_odd _,Nat.or_lt_two_pow (st.keysFit x hx).2 wf⟩
private theorem live_keys {w R B} (s : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (b k : ℕ) (v : BitVec w) (kf : k<2^w) : ∀a∈(cells.update (b,k) v).support,a.2<2^w := by
  intro a ha
  by_cases eq : a=(b,k)
  · simpa [eq] using kf
  · have nz := Finsupp.mem_support_iff.mp ha
    rw [Finsupp.update_apply,if_neg eq] at nz
    exact (st.keysFit _ (Finsupp.mem_support_iff.mpr nz)).2
private theorem cache_local_bound {w R B} (s : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (b k i : ℕ) (v : BitVec w) (kf : k<2^w) (ile : i≤ st.pages.length) (a : ℕ) (ha : a< B) :
    ∀j,0< j → j≤ st.pages.length → retireLocalCache st.pages (cells.update (b,k) v) st.cache b i a j<2^w := by
  have cb (j : ℕ) (p : 0< j) (h : j≤ st.pages.length) := (st.bounded a ha j p h).2
  by_cases eq : a=b
  · simp only [retireLocalCache,if_pos eq]
    apply refresh_bound _ _ _ _ _ ile (fun j _ _ => key_bound _ _ _ _ (live_keys _ _ st _ _ _ kf)) cb
  · simpa only [retireLocalCache,if_neg eq] using cb
theorem result (hops : NativeWordActionsSpec) (hclear : LastBankCacheClearSpec)
    (hrepair : InstalledBankRepairAllSpec) (hcompact : InstalledBankCompactionSpec) (hbranch : InstalledBankBranchesSpec)
    (himages : RetiringBankLayoutSpec) (hreclaim : PackedPageReclamationSpec)
    (depth : ∀u,(tournamentPath u).length ≤ Nat.clog 2 (u+2)) : BankRetirementTailSpec := by
  intro R B b e w P ω s start cells st
  dsimp only;intro hw hb qmem empty prep pc code
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let n := st.pages.length
  let idx := st.pages.idxOf q
  let i := idx+1
  let after := cells.update (b,k) (s.mem 10)
  let L := afterBankPages B cells st.pages b k (s.mem 10)
  let C := afterBankCache B cells st.pages st.cache b k (s.mem 10)
  let C0 := retireLocalCache st.pages after st.cache b i
  let C1 := retireParentCache st.pages after st.cache b i
  let prior := sharedLaneWord B st.pages after C0
  let cleared := retiringBankField B st.pages after C0
  let parents := retiringBankField B st.pages after C1
  let movedRaw := sharedLaneWord B L after C1
  let finalRaw := sharedLaneWord B L after C
  have bi : 0< B := by omega
  have idxfit : idx< n := List.idxOf_lt_length_of_mem qmem
  have ile : i≤ n := by dsimp [i];omega
  have ip : 0< i := Nat.zero_lt_succ _
  have np : 0< n := by omega
  have wf : 2<2^w := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hw)
  have cap := dropFit st.capacity (nbound st.live)
  have fit : bankFits (sharedBankGuard R B) w n := cap
  have cap' := dropFit fit (show n-1≤ n by omega)
  have lim : n<2^(w-1) := by
    have := cap;change sharedBankGuard R B+(sharedBankGuard R B+1)*(n+1)<2^(w-1) at this
    nlinarith
  have nf : n<2^w := lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have ⟨len,clearEq,parentEq,moveEq,lastEq⟩ := himages.1 w B b k cells st.pages st.cache (s.mem 10) qmem empty
  change L.length=n-1 at len
  change ∀j f,f< sharedBankStride B → cleared j f=(if j=n ∧ 4*B< f then 0 else prior j f) at clearEq
  change ∀j f,f< sharedBankStride B → parents j f=(if 0< j ∧ 4*B< f then tournamentCacheWord w (n-1) (C1 (f-(4*B+1))) j else cleared j f) at parentEq
  change ∀j f,f< sharedBankStride B → movedRaw j f=(if f≤4*B then if j=n then 0 else if j=i then parents n f else parents j f else parents j f) at moveEq
  change ∀a,C a=if i< n then refreshTournament (n-1) (sharedRowKeys after L a) (C1 a) i else C1 a at lastEq
  let U0 := start.mem
  let U1 := decMap R B n U0
  let U := Function.update U1 (parent R B) (BitVec.ofNat w (n/2))
  have val30 : U0 30=BitVec.ofNat w n := prep.pageWord
  have big (f : ℕ) := bigF R B 0 f
  have rg : Guarded R B (row R B) := guard0 _ _ 2 (by dsimp [sharedBankStride];omega)
  have lg : Guarded R B (last R B) := guard0 _ _ (4*B) (by dsimp [sharedBankStride];omega)
  have pg : Guarded R B (parent R B) := guard0 _ _ (4*B+1) (by dsimp [sharedBankStride];omega)
  have la30 : last R B≠30 := by have := big (4*B);change F R B 0 (4*B)≠30;omega
  have pa30 : parent R B≠30 := by have := big (4*B+1);change F R B 0 (4*B+1)≠30;omega
  have row30 : row R B≠30 := by have := big 2;change F R B 0 2≠30;omega
  have bu30 : bucket R B≠30 := by have := big 3;change F R B 0 3≠30;omega
  have laPa : last R B≠parent R B := by dsimp [last,parent,packedPageField];omega
  have rla : row R B≠last R B := by dsimp [row,last,packedPageField];omega
  have rpa : row R B≠parent R B := by dsimp [row,parent,packedPageField];omega
  have bla : bucket R B≠last R B := by dsimp [bucket,last,packedPageField];omega
  have bpa : bucket R B≠parent R B := by dsimp [bucket,parent,packedPageField];omega
  have last1 : U1 (last R B)=BitVec.ofNat w n := by simp [U1,decMap,Function.update_of_ne la30]
  have ul : U (last R B)=BitVec.ofNat w n := by simp [U,Function.update_of_ne laPa,last1]
  have ur : U (row R B)=BitVec.ofNat w i := by simp [U,U1,decMap,U0,Function.update_of_ne rpa,Function.update_of_ne rla,Function.update_of_ne row30];exact prep.rowWord
  have ub : (U (bucket R B)).toNat=q := by simp [U,U1,decMap,U0,Function.update_of_ne bpa,Function.update_of_ne bla,Function.update_of_ne bu30];exact prep.bucketWord
  have un : U 30=BitVec.ofNat w (n-1) := by simp [U,U1,decMap,Function.update_of_ne pa30.symm]
  have up : U (parent R B)=BitVec.ofNat w (n/2) := Function.update_self ..
  have keyFits := live_keys s cells st b k (s.mem 10) (s.mem 6).isLt
  have c0bound := cache_local_bound s cells st b k i (s.mem 10) (s.mem 6).isLt ile
  have cx (a : ℕ) (ab : a< B) : ∀j,0< j → j≤ n-1 → C1 a j<2^w :=
    refresh_bound _ _ _ _ _ (by omega) (fun j _ _ => key_bound after st.pages a j keyFits)
     (fun j p le => c0bound a ab j p (by omega))
  have helper (a : ℕ) (ab : a< B) : sharedCacheField B a< sharedBankStride B := by dsimp [sharedCacheField,sharedBankStride];omega
  have cc (a j : ℕ) (ab : a< B) (jp : 0< j) : cleared j (sharedCacheField B a)=tournamentCacheWord w (n-1) (C0 a) j := by
    have above : 4*B< sharedCacheField B a := by dsimp [sharedCacheField];omega
    dsimp only [cleared,retiringBankField];rw [if_pos ⟨jp,above⟩];simp [sharedCacheField,n]
  have ck (a j : ℕ) (ab : a< B) (jp : 0< j) (jl : j≤ n-1) : cleared j (4*a+2)=BitVec.ofNat w (sharedRowKeys after st.pages a j) := by
    rw [show cleared j (4*a+2)=sharedLaneWord B st.pages after C0 j (4*a+2) from
      himages.2 w B st.pages after C0 j (4*a+2) (by dsimp [sharedBankStride];omega) jp jl]
    exact keyWord after st.pages C0 ab jp (by change j≤ n;omega)
  let odd := s.mem
  have v0 : View R B start odd prior U0 := ⟨prep.directory,prep.arena,fun _ _ => rfl⟩
  let pre := fun c : Config w => View R B c odd prior U0
  have run1 := dec_pass R B n P ω odd U0 prior np (by omega) val30
  have run2 := two_pass R B P ω odd U1 prior hops
  have run3 := divide_pass R B n P ω odd U1 prior bi wf nf last1
  have run4 := clear_pass R B n P ω odd U prior bi np fit ul hclear
  have clearStage : Pass P ω (clearLastCaches R B) 0 (fun d => View R B d odd prior U) (fun d => View R B d odd cleared U) :=
    pass_adapt run4 (fun _ z => z) (fun _ v => map_view v (fun _ _ => rfl) (fun j _ f hf => (clearEq j f hf).symm))
  let pCost := B*(29*(tournamentPath (n/2)).length+2)
  have run5 := repair_pass R B (parent R B) (n-1) (n/2) P ω (sharedRowKeys after st.pages) C0 odd U cleared hw
    (by omega) cap' pg up
    (fun a ab j jp jl => ⟨key_bound after st.pages a j keyFits,c0bound a ab j jp (by omega),ck a j ab jp jl⟩)
    (fun a ab j jp => cc a j ab jp) hrepair
  have parentStage : Pass P ω (repairAll R B (parent R B)) pCost (fun d => View R B d odd cleared U) (fun d => View R B d odd parents U) :=
    pass_adapt run5 (fun _ z => z) (fun _ v => map_view v (fun _ _ => rfl) (fun j _ f hf => (parentEq j f hf).symm))
  let mv := st.pages[n-1]'(by omega)
  have hm : st.pages[n-1]?=some mv := List.getElem?_eq_getElem (by omega)
  have ⟨movOdd,movFit⟩ := highSlots s cells st (by omega) mv (List.mem_of_getElem? hm)
  have header : (parents n (4*B)).toNat=mv := by
    have norm : ¬(n=0 ∨ st.pages.length< n) := by change ¬(n=0 ∨ n< n);omega
    simp [parents,retiringBankField,sharedLaneWord,norm,hm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt movFit]
  let D := fun a => if a=q then (0 : BitVec w) else if a=mv then BitVec.ofNat w (2*sharedBankStride B*i) else odd a
  have run6 := compact_pass R B n i P ω odd U parents bi ip ile fit ul ur (header ▸ movOdd) (ub ▸ slot_odd k) hcompact
  have movedStage : Pass P ω (compact R B) 0 (fun d => View R B d odd parents U) (fun d => View R B d D movedRaw U) :=
    pass_adapt run6 (fun _ z => z) (fun _ v => map_view v (fun a _ => by simp [D,ub,header]) (fun j _ f hf => (moveEq j f hf).symm))
  have run7 := cmp_pass R B n i P ω D U movedRaw bi ip ile (by omega) lim un ur
  let cost := B*(29*Nat.clog 2 (n+2)+2)
  have time (j : ℕ) (jl : j≤ n) : B*(29*(tournamentPath j).length+2)≤ cost := by
    have db := (depth j).trans (Nat.clog_mono_right 2 (show j+2≤ n+2 by omega))
    dsimp [cost];gcongr
  have lastCase (eq : i=n) : C=C1 := by funext a;rw [lastEq,if_neg (by omega)]
  have moveCase (neq : i≠n) :
      Pass P ω (repairAll R B (row R B)) cost (fun s => View R B s D movedRaw U) (fun d => View R B d D finalRaw U) := by
    have lt : i< n := by omega
    have run := repair_pass R B (row R B) (n-1) i P ω (sharedRowKeys after L) C1 D U movedRaw hw (by omega) cap' rg ur
      (fun a ab j jp jl => ⟨key_bound after L a j keyFits,cx a ab j jp jl,keyWord after L C1 ab jp (by omega)⟩)
      (fun a ab j jp => by simpa [len] using cacheWord after L C1 ab jp) hrepair
    apply pass_pad (pass_adapt run (fun _ v => v) ?_) (time _ ile)
    intro d v
    apply map_view v (fun _ _ => rfl)
    intro j jp f hf
    have out := postcache L after C1 C j f hf
    rw [len] at out
    dsimp only [finalRaw,movedRaw];rw [out,lastEq,if_pos lt]
  have run8 := branch_pass i n (repairAll R B (row R B)) cost (fun d => View R B d D movedRaw U)
    (fun d => View R B d D finalRaw U) (fun _ _ eq v => use_view v eq.symm) (fun _ _ eq v => use_view v eq.symm)
    (fun eq _ v => by simpa only [finalRaw,lastCase eq] using v) moveCase hbranch
  have chain := pass_seq run1 (pass_seq run2 (pass_seq run3 (pass_seq clearStage (pass_seq parentStage
    (pass_seq movedStage (pass_seq run7 (pass_seq run8 (pass_end _))))))))
  change Pass P ω (retireTail R B) _ _ _ at chain
  obtain ⟨t,tle,done,out,internal⟩ := chain e start pc code v0
  have capTime : pCost≤ cost := time (n/2) (by omega)
  refine ⟨t,?_,done,?_,?_,out.arena,?_,internal⟩
  · change t≤(retireTail R B).size+2*B*(29*Nat.clog 2 (n+2)+2)
    have eq : 2*B*(29*Nat.clog 2 (n+2)+2)=cost+cost := by dsimp [cost];ring
    rw [eq];omega
  · rw [out.keep 30 (guard30 R B),un,len]
  · intro a ao
    have qpos : st.pages[idx]?=some q := List.getElem?_idxOf qmem
    have pageEq : L=compactPageOrder st.pages idx mv := by simp [L,afterBankPages,qmem,empty,hm,idx,q,n,k,mv]
    have rule := (hreclaim.1 st.pages idx q mv st.live.1 qpos hm).2.2 a
    rw [out.directory _ ao];change (D a).toNat=2*sharedBankStride B*pageNumber L a;rw [pageEq,rule]
    have df : 2*sharedBankStride B*i<2^w := by
      have u := Nat.mul_le_mul_left (2*sharedBankStride B) ile
      have fitlarge : 2*sharedBankStride B ≤ sharedBankGuard R B := by dsimp [sharedBankGuard];omega
      have bound := Nat.mul_le_mul_right n fitlarge
      have := fit;unfold bankFits at this
      nlinarith only [u,bound,this,Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤ w by omega)]
    by_cases eq : a=q
    · simp [D,eq]
    by_cases me : a=mv
    · subst a;simp only [D,if_neg eq,if_true,reduceCtorEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt df];rfl
    · simp [D,eq,me,odd,st.directory _ ao]
  · intro a ge ev n30 nlast nparent protect
    rw [out.keep _ ⟨ge,ev,protect⟩]
    simp [U,U1,U0,decMap,Function.update_of_ne nparent,Function.update_of_ne nlast,Function.update_of_ne n30]

end BankEraseProof.Tail

namespace BankEraseProof.Start

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem next {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (i : ℕ) :
    run P ω s (i+1)=step P ω (run P ω s i) := Function.iterate_succ_apply' _ _ _

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private def temps (R B b : ℕ) : Finset ℕ := {0,2,4,8,12,14,18,28,packedCountReg R b,row R B,bucket R B}

private theorem fillPrepared {w R B b : ℕ} (hm : SharedBankStorageSpec) (s d : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) (hb : b<B)
    (r : d.mem (row R B)=BitVec.ofNat w (pageNumber st.pages (directorySlot (s.mem 6).toNat)))
    (q : (d.mem (bucket R B)).toNat=directorySlot (s.mem 6).toNat)
    (n : d.mem 28=BitVec.ofNat w (cells.update (b,(s.mem 6).toNat) (s.mem 10)).support.card)
    (counts : ∀ a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation (cells.update (b,(s.mem 6).toNat) (s.mem 10)) a))
    (frame : ∀ a,a∉temps R B b → d.mem a=s.mem a) : InsertPrepared R B b s d cells st := by
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let A := packedPageField base stride
  let count := packedCountReg R b
  let rowReg := row R B
  let bucketReg := bucket R B
  have countRange : 32 ≤ count ∧ count<2*base := by dsimp [count,base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rbig : 32 ≤ rowReg := highField
  have qbig : 32 ≤ bucketReg := highField
  have re : rowReg%2=0 := evenField _ _ _ _
  have qe : bucketReg%2=0 := evenField _ _ _ _
  have ceven : count%2=0 := by simp [count,packedCountReg,packedCoreReg]
  have ok (a : ℕ) (lo : 30 ≤ a) (nC : a≠count) (nR : a≠rowReg) (nQ : a≠bucketReg) : a∉temps R B b := by
    change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have source (a : ℕ) (n0 : a≠0) (n2 : a≠2) (n4 : a≠4) (n8 : a≠8) (n12 : a≠12) (n14 : a≠14)
      (n18 : a≠18) (n28 : a≠28) (lo : a<32) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have od (a : ℕ) (h : a%2=1) : d.mem a=s.mem a := by
    apply frame; change a∉({0,2,4,8,12,14,18,28,count,rowReg,bucketReg} : Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have sizeRow : 2<stride ∧ 3<stride := by dsimp [stride,sharedBankStride]; omega
  have goodField (j g : ℕ) (hg : g<stride) (otherR : ¬(j=0 ∧ g=2)) (otherQ : ¬(j=0 ∧ g=3)) : d.mem (A j g)=s.mem (A j g) := by
    have low : 2*base ≤ A j g := by dsimp [A,packedPageField]; omega
    apply frame
    apply ok _ (by omega) (by omega)
    · exact fun eq => otherR ((sameField hg sizeRow.1).mp eq)
    · exact fun eq => otherQ ((sameField hg sizeRow.2).mp eq)
  have old := (hm.2.2 R B w ⟨s,cells⟩ s st).1
  have view : BankPayloadView base B d cells := by
    intro a ha k hk
    have value := old a ha k hk
    have dir (t : ℕ) : (s.mem (directorySlot t)).toNat=2*stride*pageNumber st.pages (directorySlot t) := st.directory _ (slot_odd t)
    have fd := payloadField (base:=base) s.mem st.pages dir a k
    have identical : payloadAddress d.mem base a k=payloadAddress s.mem base a k := by simp only [payloadAddress,od _ (slot_odd _)]
    have gf : 4*a+k%2<stride := by dsimp [stride,sharedBankStride]; omega
    have changeWord : d.mem (payloadAddress s.mem base a k)=s.mem (payloadAddress s.mem base a k) := by
      rw [fd]; exact goodField _ _ gf (by omega) (by omega)
    dsimp only; rw [identical,changeWord]; exact value
  refine ⟨source 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    source 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    r,q,n,source 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    counts,view,od,?_,frame⟩
  intro j hj g hg; exact goodField j g hg (by omega) (by omega)

private theorem beforeWord (w n : ℕ) (hn : 0<n) : BitVec.ofNat w n-1=BitVec.ofNat w (n-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [Nat.succ_eq_add_one,Nat.add_one_sub_one,←BitVec.ofNat_add_ofNat i 1]
  simp

theorem result (hmeta : InstalledBankMetadataSpec) (hstorage : SharedBankStorageSpec) (hplan : SharedBankWritePlanSpec) :
    InstalledEraseStartSpec := by
  intro R B b e w P ω s cells st
  dsimp only; intro hw hb pc codeId codeCount old zero
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let v := s.mem 10
  let after := cells.update (b,k) v
  let c := packedCountReg R b
  let r := row R B
  let t := bucket R B
  let base := sharedBankBase R B
  let i := (identify R B).size
  let l := (counterUpdate R b false).size
  let mid := run P ω s i
  let d := run P ω mid l
  have nz : cells (b,k)≠0 := old
  have zz : v=0 := zero
  have live : (b,k)∈cells.support := Finsupp.mem_support_iff.mpr nz
  have origPos : 0<cells.support.card := Finset.card_pos.mpr ⟨_,live⟩
  have bankPos : 0<bankPopulation cells b := by
    apply Finset.card_pos.mpr
    exact ⟨k,Finset.mem_image.mpr ⟨(b,k),Finset.mem_filter.mpr ⟨live,rfl⟩,rfl⟩⟩
  have found : q∈st.pages := by
    apply List.mem_toFinset.mp; rw [st.live.2]; exact Finset.mem_image.mpr ⟨(b,k),live,rfl⟩
  have nFit : bankFits (sharedBankGuard R B) w st.pages.length := by
    have card := congrArg Finset.card st.live.2
    rw [List.toFinset_card_of_nodup st.live.1] at card
    have np : st.pages.length ≤ cells.support.card := card.trans_le Finset.card_image_le
    have bound := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show st.pages.length+1≤cells.support.card+1 by omega)
    have cap := st.capacity; unfold bankFits at cap ⊢; omega
  have stepI := hmeta.1 R B e w P ω s st.pages hw pc codeId nFit (st.directory _ (slot_odd k))
  obtain ⟨bucketI,rowI,fi,pcI⟩ := stepI
  have stepC := hmeta.2.1 R b (e+i) w false P ω mid (pcI _ le_rfl) codeCount
  obtain ⟨sizeC,bankC,fc,pcC⟩ := stepC
  have plan := hplan R B w cells s.mem st b k v hb (s.mem 6).isLt hw
  have supportSize : after.support.card=cells.support.card-1 := by simpa only [after,if_neg nz,if_pos zz] using plan.1
  have countPlan (a : ℕ) : bankPopulation after a=if a=b then bankPopulation cells a-1 else bankPopulation cells a := by
    simpa only [after,if_neg nz,if_pos zz] using plan.2.1 a
  change ∀a,a≠0 → a≠14 → a≠18 → a≠r → a≠t → mid.mem a=s.mem a at fi
  change ∀a,a≠0 → a≠28 → a≠c → d.mem a=mid.mem a at fc
  have crange (a : ℕ) (ha : a<B) : 32 ≤ packedCountReg R a ∧ packedCountReg R a<2*base := by
    dsimp [base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have cb : 32 ≤ c ∧ c<2*base := crange b hb
  have rl : 2*base ≤ r := by dsimp [r,base,row,packedPageField]; omega
  have tl : 2*base ≤ t := by dsimp [t,base,bucket,packedPageField]; omega
  have changeRow : d.mem r=BitVec.ofNat w (pageNumber st.pages q) := by
    rw [fc r (by omega) (by omega) (by omega)]
    have raw : (mid.mem r).toNat=pageNumber st.pages q := rowI
    rw [←raw]; simp
  have changeBucket : (d.mem t).toNat=q := by rw [fc t (by omega) (by omega) (by omega)]; exact bucketI
  have total : d.mem 28=BitVec.ofNat w after.support.card := by
    change d.mem 28=mid.mem 28-1 at sizeC
    rw [sizeC,fi _ (by decide) (by decide) (by decide) (by omega) (by omega),st.sizeWord,supportSize,beforeWord w _ origPos]
  have counts (a : ℕ) (ha : a<B) : d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation after a) := by
    let x := packedCountReg R a
    have xl : 32≤x ∧ x<2*base := crange a ha
    have was : mid.mem x=BitVec.ofNat w (bankPopulation cells a) :=
      (fi _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (st.counts _ ha)
    change d.mem x=_
    rw [countPlan]; by_cases same : a=b
    · subst a
      rw [if_pos rfl,show d.mem x=mid.mem x-1 from bankC,was,beforeWord w _ bankPos]
    · have off : x≠c := by dsimp [x,c,packedCountReg,packedCoreReg]; omega
      rw [if_neg same,fc _ (by omega) (by omega) off]; exact was
  have frame (a : ℕ) (h : a∉temps R B b) : d.mem a=s.mem a := by
    change a∉({0,2,4,8,12,14,18,28,c,r,t}:Finset ℕ) at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact (fc _ (by omega) (by omega) (by omega)).trans (fi _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have prep := fillPrepared hstorage s d cells st hb changeRow changeBucket total counts frame
  refine ⟨?_,found,?_⟩
  · rw [forward]; exact prep
  · intro j hj
    by_cases h : j ≤ i
    · exact pcI j h
    · let u := j-i
      have eq : j=i+u := by dsimp [u]; omega
      have le : u≤l := by change j ≤ i+l at hj; omega
      rw [eq,forward]; change (run P ω mid u).pc=e+(i+u)
      rw [pcC u le,Nat.add_assoc]

end BankEraseProof.Start

namespace BankEraseProof.Put

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem keyWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) (le : j ≤ pages.length) :
    sharedLaneWord B pages cells cache j (4*b+2)=BitVec.ofNat w (sharedRowKeys cells pages b j) := by
  have look : j-1<pages.length := by omega
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ pages.length<j))]
  simp [sharedRowKeys,show 4*b+2<4*B by omega,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,
    List.getElem?_eq_getElem look,show j≠0 by omega]
private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length<j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

theorem result (hput : InstalledBankPayloadSpec) (himage : StableBankImageSpec) : InstalledErasePayloadSpec := by
  intro R B b e w P ω s pre cells st
  dsimp only; intro hw hb found pc code prep
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let v := s.mem 10
  let after := cells.update (b,k) v
  let i := st.pages.idxOf q+1
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let p := 4*b+k%2
  let m := 4*b+2
  let c := sharedCacheField B b
  let r := row R B
  let t := bucket R B
  let x := payloadUpdate R B b
  let d := run P ω pre x.size
  obtain ⟨key,value,rowWord,bucketWord,total,pages,counts,view,directory,rows,prepFrame⟩ := prep
  have cap : bankFits (sharedBankGuard R B) w st.pages.length := by
    have nl := nbound st.live
    have h := st.capacity
    have u := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show st.pages.length+1≤cells.support.card+1 by omega)
    unfold bankFits at h ⊢; omega
  have ptr (j : ℕ) : (pre.mem (directorySlot j)).toNat=2*stride*pageNumber st.pages (directorySlot j) := by
    rw [directory _ (slot_odd _)]; exact st.directory _ (slot_odd _)
  have update := hput R B b hb P e w ω pre cells st.pages hw pc code view ptr (by rw [key]; exact found) cap
  dsimp only at update
  rw [key,value] at update
  have idx : pageNumber st.pages q=i := by simp [pageNumber,i,show q∈st.pages from found]
  change BankPayloadView base B d after ∧ d.mem (F (pageNumber st.pages q) p)=v ∧
    d.mem (F (pageNumber st.pages q) m)=BitVec.ofNat w (bankPageMinimum after b q) ∧
    (∀ a,a≠0 → a≠2 → a≠4 → a≠8 → a≠12 → a≠14 → a≠F (pageNumber st.pages q) p → a≠F (pageNumber st.pages q) m → d.mem a=pre.mem a) ∧
    ∀u≤x.size,(run P ω pre u).pc=e+u at update
  rw [idx] at update
  obtain ⟨newView,put,newMin,frame,time⟩ := update
  have high (j f : ℕ) : 2*base ≤ F j f := by dsimp [base,F,packedPageField]; omega
  have ge : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have ip : 0 < i := by dsimp [i]; omega
  have fs : 2<stride ∧ 3<stride := by dsimp [stride,sharedBankStride]; omega
  have ps : p<stride := by dsimp [p,stride,sharedBankStride]; omega
  have ms : m<stride := by dsimp [m,stride,sharedBankStride]; omega
  have temporary (j : ℕ) (lo : 16 ≤ j) (noP : j≠F i p) (noM : j≠F i m) : d.mem j=pre.mem j :=
    frame j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) noP noM
  have lower (j : ℕ) (lo : 16≤j) (up : j<2*base) : d.mem j=pre.mem j :=
    temporary _ lo (by have := high i p; omega) (by have := high i m; omega)
  have sentinel (f : ℕ) (hf : f<stride) : d.mem (F 0 f)=pre.mem (F 0 f) := by
    have off (g : ℕ) (hg : g<stride) : F 0 f≠F i g := fun eq => by have h := ((sameField hf hg).mp eq).1; omega
    exact temporary _ (by have := high 0 f; omega) (off p ps) (off m ms)
  have even (j f : ℕ) : F j f%2=0 := by simp [F,packedPageField]
  have od (j : ℕ) (h : j%2=1) : d.mem j=s.mem j := by
    have off (g : ℕ) : j≠F i g := by have := even i g; omega
    exact (frame _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (off _) (off _)).trans (directory j h)
  have crange (a : ℕ) (ha : a<B) : 32 ≤ packedCountReg R a ∧ packedCountReg R a<2*base := by
    dsimp [base,packedCountReg,packedCoreReg,sharedBankBase]; omega
  have rhi : 2*base ≤ r := high 0 2
  have thi : 2*base ≤ t := high 0 3
  have updated (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B st.pages after st.cache j f := by
    have h := himage.1 w B b k cells st.pages st.cache v (st.cache b) hb st.live found j f hf
    have unchanged : Function.update st.cache b (st.cache b)=st.cache := by
      funext a; by_cases eq : a=b <;> simp [eq,Function.update_of_ne]
    rw [unchanged] at h; rw [h]; unfold stableBankField
    change d.mem (F j f)=if j=i ∧ f=p then v else if j=i ∧ f=m then _ else
      if 0<j ∧ f=c then _ else sharedLaneWord B st.pages cells st.cache j f
    by_cases hit : j=i ∧ f=p
    · rw [if_pos hit,hit.1,hit.2]; exact put
    rw [if_neg hit]; by_cases lh : j=i ∧ f=m
    · rw [if_pos lh,lh.1,lh.2]; exact newMin
    rw [if_neg lh]
    have raw := (temporary (F j f) (by have := high j f; omega) (fun eq => hit ((sameField hf ps).mp eq))
      (fun eq => lh ((sameField hf ms).mp eq))).trans ((rows j jp f hf).trans (st.arena j f hf))
    rw [raw]; by_cases ch : f=c
    · rw [if_pos ⟨jp,ch⟩,ch]; exact cacheWord cells st.pages st.cache hb jp
    · rw [if_neg (by omega : ¬(0<j ∧ f=c))]
  have core (a : ℕ) (ha : a<R) : d.mem (packedCoreReg a)=s.mem (packedCoreReg a) := by
    have cb := crange b hb
    have rg : 32 ≤ packedCoreReg a ∧ packedCoreReg a<packedCountReg R b := by dsimp [packedCoreReg,packedCountReg]; omega
    apply (lower _ (by omega) (by omega)).trans
    apply prepFrame; change packedCoreReg a∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have zeros (f : ℕ) (hf : f<stride) (f2 : f≠2) (f3 : f≠3) : d.mem (F 0 f)=0 := by
    have orig : pre.mem (F 0 f)=s.mem (F 0 f) := by
      apply prepFrame
      change F 0 f∉({0,2,4,8,12,14,18,28,packedCountReg R b,r,t}:Finset ℕ)
      have nr : F 0 f≠r := fun eq => f2 ((sameField hf fs.1).mp eq).2
      have nt : F 0 f≠t := fun eq => f3 ((sameField hf fs.2).mp eq).2
      have h := high 0 f; have cb := crange b hb
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    rw [sentinel f hf,orig,st.arena 0 f hf]; simp [sharedLaneWord]
  have six : d.mem 6=s.mem 6 := by
    have a := high i p; have b' := high i m
    exact (frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans key
  refine ⟨?_,newView,six,time⟩
  refine ⟨(sentinel 2 fs.1).trans (rowWord.trans (congrArg (BitVec.ofNat w) idx)),
    (congrArg BitVec.toNat (sentinel 3 fs.2)).trans bucketWord,(lower 28 (by decide) (by omega)).trans total,
    (lower 30 (by decide) (by omega)).trans (pages.trans st.pageWord),?_,od,updated,core,zeros⟩
  intro a ha; exact (lower _ (by have := (crange a ha).1; omega) (crange a ha).2).trans (counts a ha)

end BankEraseProof.Put

namespace BankEraseProof.Entry

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem payloadField {w base stride : ℕ} (mem : ℕ → BitVec w) (pages : List ℕ)
    (dir : ∀j,(mem (directorySlot j)).toNat=2*stride*pageNumber pages (directorySlot j)) (b k : ℕ) :
    payloadAddress mem base b k = packedPageField base stride (pageNumber pages (directorySlot k)) (4*b+k%2) := by
  rw [payloadAddress,dir]; unfold packedPageField payloadLane; ring

private theorem highField {R B i f : ℕ} : 32 ≤ packedPageField (sharedBankBase R B) (sharedBankStride B) i f := by
  unfold packedPageField sharedBankBase; omega

private theorem evenField (base stride i f : ℕ) : packedPageField base stride i f%2=0 := by
  simp [packedPageField]

private theorem cut {P : Program} {e : ℕ} {x y : RelocatableBankBlock} (h : PackedCodeAt P e ((x.seq y).emit e)) :
    PackedCodeAt P e (x.emit e) ∧ PackedCodeAt P (e+x.size) (y.emit (e+x.size)) := by
  have H : PackedCodeAt P e (x.emit e++y.emit (e+x.size)) := h
  exact ⟨leftCode H,by simpa only [x.length] using rightCode H⟩

private theorem chainCut {P : Program} {e : ℕ} {x : RelocatableBankBlock} {L}
    (h : PackedCodeAt P e ((RelocatableBankBlock.chain (x::L)).emit e)) :
    PackedCodeAt P e (x.emit e) ∧
    PackedCodeAt P (e+x.size) ((RelocatableBankBlock.chain L).emit (e+x.size)) :=
  cut (x:=x) (y:=RelocatableBankBlock.chain L) h

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem pbound (pages : List ℕ) (k : ℕ) : pageNumber pages k ≤ pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem room {R B w z : ℕ} (fit : bankFits (sharedBankGuard R B) w z) :
    2*(sharedBankBase R B+sharedBankStride B*(2*z+2))<2^(w-1) := by
  apply lt_of_le_of_lt _ fit
  dsimp only [sharedBankGuard,sharedBankBase,sharedBankStride]
  ring_nf
  omega

private theorem fieldBound {R B w z i f : ℕ} (h : bankFits (sharedBankGuard R B) w z)
    (hi : i ≤ 2*z+1) (hf : f < sharedBankStride B) :
    packedPageField (sharedBankBase R B) (sharedBankStride B) i f < 2^w := by
  have maxAddr := room h
  have bigger : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have m := Nat.mul_le_mul_left (sharedBankStride B) hi
  unfold packedPageField
  nlinarith only [maxAddr,bigger,m,hf]

private theorem keepState {w R B b} {s d d' : Config w} {cells : (ℕ×ℕ) →₀ BitVec w}
    {st : SharedBankStorage R B w cells s.mem} {cache : ℕ → ℕ → ℕ} (state : EraseBankState R B b s d cells st cache)
    (fr : ∀u,u%2=1 ∨ 28≤u → d'.mem u=d.mem u) : EraseBankState R B b s d' cells st cache := by
  let base := sharedBankBase R B
  let F := packedPageField base (sharedBankStride B)
  have f (j g : ℕ) : d'.mem (F j g)=d.mem (F j g) :=
    fr _ (Or.inr (by dsimp [F,base,packedPageField,sharedBankBase]; omega))
  refine ⟨(f 0 2).trans state.rowWord,(congrArg BitVec.toNat (f 0 3)).trans state.bucketWord,
    (fr 28 (Or.inr (by decide))).trans state.sizeWord,(fr 30 (Or.inr (by decide))).trans state.pageWord,?_,
    fun i hi => (fr _ (Or.inl hi)).trans (state.directory i hi),fun j hj g hg => (f j g).trans (state.arena j hj g hg),
    ?_,fun g hg h2 h3 => (f 0 g).trans (state.sentinel g hg h2 h3)⟩
  · intro a ha; exact (fr _ (Or.inr (by dsimp [packedCountReg,packedCoreReg]; omega))).trans (state.counts a ha)
  · intro a ha; exact (fr _ (Or.inr (by dsimp [packedCoreReg]; omega))).trans (state.core a ha)

private theorem keepView {w B base} (hb : 16≤base) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (h : BankPayloadView base B s cells)
    (fr : ∀u,u%2=1 ∨ 28≤u → d.mem u=s.mem u) : BankPayloadView base B d cells := by
  intro b hB k kbound
  have addr : payloadAddress d.mem base b k=payloadAddress s.mem base b k := by
    simp only [payloadAddress,fr _ (Or.inl (slot_odd k))]
  have ge : 28≤payloadAddress s.mem base b k := by dsimp [payloadAddress,payloadLane]; omega
  dsimp only; rw [addr,fr _ (Or.inr ge)]; exact h b hB k kbound

private theorem combineClock {e x y w P ω} (s : Config w)
    (one : ∀u≤x,(run P ω s u).pc=e+u) (two : ∀u≤y,(run P ω (run P ω s x) u).pc=e+x+u) :
    ∀u≤x+y,(run P ω s u).pc=e+u := by
  intro u hu; by_cases early : u≤x
  · exact one u early
  · have eq : u=x+(u-x) := by omega
    rw [eq,forward,two _ (by omega),Nat.add_assoc]

private theorem scanRowsLength (B : ℕ) : (bankPageScanRows B).length=6*B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [bankPageScanRows,List.length_append,ih,show bankPageScanPair.length=6 from rfl]; omega
private theorem scanSize (B : ℕ) : (bankPageScanBlock B).length=8+6*B := by
  simp only [bankPageScanBlock,List.length_append,scanRowsLength,show bankPageScanSetup.length=8 from rfl]

private theorem layout {R B b e done : ℕ} {P : Program} (installed : PackedCodeAt P e (code R B false b e done)) :
    let I := identify R B
    let C := counterUpdate R b false
    let U := payloadUpdate R B b
    let L := RelocatableBankBlock.literal 8 (2*sharedBankBase R B)
    let S := RelocatableBankBlock.simple (bankPageScanBlock B)
    let N := repair R B b (row R B)
    let Y := retire R B b
    let Z := RelocatableBankBlock.zero 12 Y N
    let e1 := e+I.size
    let e2 := e1+C.size
    let e3 := e2+U.size
    let e4 := e3+L.size
    let e5 := e4+S.size
    PackedCodeAt P e (I.emit e) ∧ PackedCodeAt P e1 (C.emit e1) ∧ PackedCodeAt P e2 (U.emit e2) ∧
    PackedCodeAt P e3 (L.emit e3) ∧ PackedCodeAt P e4 (S.emit e4) ∧ PackedCodeAt P e5 (Z.emit e5) ∧
    PackedCodeAt P (eraseJoin R B b e) ((finish R B done).emit (eraseJoin R B b e)) := by
  dsimp only
  have full : PackedCodeAt P e (((erase R B b).seq (finish R B done)).emit e) := installed
  obtain ⟨body,fin⟩ := cut full
  let L := RelocatableBankBlock.literal 8 (2*sharedBankBase R B)
  let S := RelocatableBankBlock.simple (bankPageScanBlock B)
  let Z := RelocatableBankBlock.zero 12 (retire R B b) (repair R B b (row R B))
  have body' : PackedCodeAt P e ((RelocatableBankBlock.chain [identify R B,counterUpdate R b false,payloadUpdate R B b,L,S,Z]).emit e) := body
  obtain ⟨a,bs⟩ := chainCut (x:=identify R B) (L:=[counterUpdate R b false,payloadUpdate R B b,L,S,Z]) body'
  obtain ⟨ctr,cs⟩ := chainCut bs
  obtain ⟨c,ds⟩ := chainCut cs
  obtain ⟨d,es⟩ := chainCut ds
  obtain ⟨f,gs⟩ := chainCut es
  obtain ⟨g,_⟩ := chainCut gs
  have endEq : e+(erase R B b).size=eraseJoin R B b e := by
    change e+((identify _ _).size+((counterUpdate _ _ false).size+((payloadUpdate _ _ _).size+(L.size+(S.size+
      ((3+(2+(repair R B b (row R B)).size+(retire R B b).size))+0))))))=_
    unfold eraseJoin eraseDropEntry eraseKeepEntry eraseTestEntry
    change _ = e+(identify _ _).size+(counterUpdate _ _ false).size+(payloadUpdate _ _ _).size+L.size+S.size+4+(repair _ _ _ _).size+1+(retire _ _ _).size
    omega
  rw [endEq] at fin; exact ⟨a,ctr,c,d,f,g,fin⟩
theorem result (hstart : InstalledEraseStartSpec) (hput : InstalledErasePayloadSpec) (hword : NativeWordActionsSpec)
    (hscan : RawBankPageScanSpec) (hbranch : InstalledBankBranchesSpec) : InstalledEraseEntrySpec := by
  intro R B b e done w P ω s cells st
  dsimp only; intro hw hb pc code old zero
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let v := s.mem 10
  let after := cells.update (b,k) v
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let I := identify R B
  let C := counterUpdate R b false
  let U := payloadUpdate R B b
  let L := RelocatableBankBlock.literal 8 (2*base)
  let S := RelocatableBankBlock.simple (bankPageScanBlock B)
  let N := repair R B b (row R B)
  let Y := retire R B b
  let e1 := e+I.size
  let e2 := e1+C.size
  let e3 := e2+U.size
  let e4 := e3+L.size
  let e5 := e4+S.size
  let h0 := I.size+C.size
  let h1 := h0+U.size
  let h2 := h1+L.size
  let h3 := h2+S.size
  let pre := run P ω s h0
  let filled := run P ω pre U.size
  let loaded := run P ω filled L.size
  let scanned := run P ω loaded S.size
  let d := run P ω scanned 4
  obtain ⟨idAt,countAt,putAt,litAt,scanAt,testAt,endAt⟩ := layout code
  have st0 := hstart R B b e w P ω s cells st hw hb pc idAt countAt old zero
  obtain ⟨prepared,found,startClock⟩ := st0
  have c0 : pre.pc=e2 := by rw [show e2=e+h0 by dsimp [e2,e1,h0]; omega]; exact startClock _ le_rfl
  have st1 := hput R B b e2 w P ω s pre cells st hw hb found c0 putAt prepared
  obtain ⟨bank,view,key1,putClock⟩ := st1
  let ops : List BankWordAction := [.literal 8 (2*base)]
  have valid : ∀u∈ops,u.valid := by
    intro u hu; simp only [ops,List.mem_singleton] at hu; subst u; change (8:ℕ)≠0; decide
  have al : BankWordAction.code ops=L.emit e3 := by simp [BankWordAction.code,BankWordAction.emit,ops,L,RelocatableBankBlock.literal,RelocatableBankBlock.simple]
  have litLink : PackedCodeAt P e3 (BankWordAction.code ops) := al ▸ litAt
  have written := hword ops valid P e3 w ω filled (putClock _ le_rfl) litLink
  have ll : (BankWordAction.code ops).length=L.size := by rw [al,L.length]
  rw [ll] at written
  obtain ⟨memWritten,loadClock⟩ := written
  have mem : loaded.mem=Function.update (Function.update filled.mem 0 1) 8 (BitVec.ofNat w (2*base)) := memWritten
  have litFrame (a : ℕ) (n0 : a≠0) (n8 : a≠8) : loaded.mem a=filled.mem a := by rw [mem,Function.update_of_ne n8,Function.update_of_ne n0]
  have large (a : ℕ) (h : a%2=1 ∨ 28≤a) : loaded.mem a=filled.mem a := litFrame a (by omega) (by omega)
  have bs : EraseBankState R B b s loaded cells st st.cache := keepState bank large
  have kv : loaded.mem 6=s.mem 6 := (litFrame 6 (by decide) (by decide)).trans key1
  have hbse : 16≤base := by dsimp [base,sharedBankBase]; omega
  have bv : BankPayloadView base B loaded after := keepView hbse filled loaded after view large
  have zp := pbound st.pages q
  have np := nbound st.live
  have coords := fieldBound st.capacity (show pageNumber st.pages q≤2*cells.support.card+1 by omega)
    (show 4*B<sharedBankStride B by dsimp [sharedBankStride]; omega)
  have edge : 2*stride*pageNumber st.pages q+2*base+8*B<2^w := by
    change 2*(base+stride*pageNumber st.pages q)+2*(4*B)<2^w at coords
    nlinarith only [coords]
  have reg : (loaded.mem 8).toNat=2*base := by rw [mem,Function.update_self,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]; omega
  have address : (loaded.mem (directorySlot (loaded.mem 6).toNat)).toNat+2*base+8*B<2^w := by
    rw [kv,bs.directory _ (slot_odd _),st.directory _ (slot_odd _)]; exact edge
  have scan := hscan P e4 B scanAt w base ω loaded after hw hbse (loadClock _ le_rfl) reg bv address
  have sl : S.size=8+6*B := scanSize B
  dsimp only at scan; rw [←sl] at scan
  obtain ⟨mark,_,_,scanAll⟩ := scan
  have test : scanned.mem 12≠0 ↔ bankPageOccupied B after q=true := by
    change scanned.mem 12≠0 ↔ bankPageOccupied B after (directorySlot (loaded.mem 6).toNat)=true at mark
    rw [kv] at mark; exact mark
  have scanClock (u : ℕ) (hu : u≤S.size) : (run P ω loaded u).pc=e4+u := (scanAll u hu).1
  have scf := (scanAll _ le_rfl).2.2.2.2.1
  have bu : EraseBankState R B b s scanned cells st st.cache := keepState bs (fun a h =>
    scf a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨places,branchPC,branchFrame,branchTime⟩ := hbranch.2 P e5 12 Y N w ω scanned hw (by decide) (scanClock _ le_rfl) testAt
  have finalState : EraseBankState R B b s d cells st st.cache :=
    keepState bu (fun a h => branchFrame a (by omega) (by omega))
  let E := eraseKeepEntry R B b e
  let D := eraseDropEntry R B b e
  let J := eraseJoin R B b e
  have keep : (e5+3)+1=E := by change e5+3+1=e5+4; omega
  have drop : (e5+3)+1+N.size+1=D := keep ▸ rfl
  have ended : (e5+3)+1+N.size+1+Y.size=J := drop ▸ rfl
  have outcome : d.pc=(if bankPageOccupied B after q then E else D) := by
    change (run P ω scanned 4).pc=_; rw [branchPC,drop,keep]
    by_cases occ : bankPageOccupied B after q=true
    · rw [if_pos occ,if_neg (test.mpr occ)]
    · have empty : scanned.mem 12=0 := by by_contra x; exact occ (test.mp x)
      rw [if_neg occ,if_pos empty]
  change PackedCodeAt P ((e5+3)+1) (N.emit _) ∧
    P[((e5+3)+1)+N.size]?=some (.jmp (((e5+3)+1)+N.size+1+Y.size)) ∧ PackedCodeAt P (((e5+3)+1)+N.size+1) (Y.emit _) at places
  rw [ended,drop,keep] at places
  have a2 : e+h0=e2 := by dsimp [h0,e2,e1]; omega
  have a3 : e+h1=e3 := by dsimp [h1]; omega
  have a4 : e+h2=e4 := by dsimp [h2]; omega
  have a5 : e+h3=e5 := by dsimp [h3]; omega
  have run1 : run P ω s h1=filled := forward s h0 U.size
  have run2 : run P ω s h2=loaded := by rw [show h2=h1+L.size from rfl,forward,run1]
  have run3 : run P ω s h3=scanned := by rw [show h3=h2+S.size from rfl,forward,run2]
  have clock1 : ∀u≤h1,(run P ω s u).pc=e+u := combineClock s startClock (by rw [a2]; exact putClock)
  have clock2 : ∀u≤h2,(run P ω s u).pc=e+u := combineClock s clock1 (by rw [run1,a3]; exact loadClock)
  have clock3 : ∀u≤h3,(run P ω s u).pc=e+u := combineClock s clock2 (by rw [run2,a4]; exact scanClock)
  have run4 : run P ω s (h3+4)=d := by rw [forward,run3]
  refine ⟨found,places.1,places.2.1,places.2.2,endAt,h3+4,by omega,?_,?_,?_⟩
  · rw [run4]; exact outcome
  · rw [run4]; exact finalState
  · intro j hj; by_cases early : j≤h3
    · exact clock3 j early
    · have split : j=h3+(j-h3) := by omega
      rw [split,forward,run3,branchTime _ (by omega),←a5,Nat.add_assoc]

end BankEraseProof.Entry

namespace BankEraseProof.First

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem keyWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) (le : j ≤ pages.length) :
    sharedLaneWord B pages cells cache j (4*b+2)=BitVec.ofNat w (sharedRowKeys cells pages b j) := by
  have look : j-1<pages.length := by omega
  rw [sharedLaneWord,if_neg (by omega : ¬(j=0 ∨ pages.length<j))]
  simp [sharedRowKeys,show 4*b+2<4*B by omega,show (4*b+2)%4=2 by omega,show (4*b+2)/4=b by omega,
    List.getElem?_eq_getElem look,show j≠0 by omega]
private theorem cacheWord {w B b j : ℕ} (cells : (ℕ×ℕ) →₀ BitVec w) (pages : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hb : b<B) (pos : 0<j) :
    sharedLaneWord B pages cells cache j (sharedCacheField B b)=tournamentCacheWord w pages.length (cache b) j := by
  let f := sharedCacheField B b
  have fl : 4*B < f := by dsimp [f,sharedCacheField]; omega
  have hi : f<5*B+1 := by dsimp [f,sharedCacheField]; omega
  have bank : f-(4*B+1)=b := by dsimp [f,sharedCacheField]; omega
  change sharedLaneWord B pages cells cache j f=_
  by_cases le : j ≤ pages.length
  · simp [sharedLaneWord,tournamentCacheWord,le,show ¬(j=0 ∨ pages.length<j) by omega,
      show ¬f<4*B by omega,show f≠4*B by omega,hi,bank]
  · simp [sharedLaneWord,tournamentCacheWord,le,show pages.length<j by omega]

private theorem pathPositive (i : ℕ) : ∀j∈tournamentPath i,0<j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases zero : i=0
    · simp [zero,tournamentPath]
    · rw [tournamentPath,dif_neg zero]
      intro j hj; rcases List.mem_cons.mp hj with same|h
      · omega
      · exact ih (i/2) (by omega) j h

private theorem keyBound {w R B} (s : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (b k : ℕ) (v : BitVec w) (hk : k<2^w) (a j : ℕ) :
    sharedRowKeys (cells.update (b,k) v) st.pages a j<2^w := by
  let after := cells.update (b,k) v
  have bound (g h : ℕ) (nz : after (g,h)≠0) : h<2^w := by
    by_cases same : (g,h)=(b,k)
    · have eq := congrArg Prod.snd same; exact (show h=k from eq) ▸ hk
    · have n : cells (g,h)≠0 := by simpa only [after,Finsupp.update_apply,if_neg same] using nz
      exact (st.keysFit _ (Finsupp.mem_support_iff.mpr n)).2
  have upper : 2^w-1<2^w := by have := Nat.two_pow_pos w; omega
  change sharedRowKeys after st.pages a j<2^w
  rw [sharedRowKeys]; split
  · exact upper
  · split
    · exact upper
    · rename_i bucket _
      dsimp only [bankPageMinimum]; split
      · exact bound _ _ (by assumption)
      · split
        · exact bound _ _ (by assumption)
        · exact upper

private theorem otherFields {w B b i j f} (after : (ℕ×ℕ) →₀ BitVec w) (L : List ℕ) (cache : ℕ → ℕ → ℕ)
    (hf : f<sharedBankStride B) (no : f≠sharedCacheField B b) :
    sharedLaneWord B L after (retireLocalCache L after cache b i) j f=sharedLaneWord B L after cache j f := by
  by_cases out : j=0 ∨ L.length<j
  · simp only [sharedLaneWord,if_pos out]
  by_cases low : f<4*B
  · simp only [sharedLaneWord,if_neg out,if_pos low]
  by_cases eq : f=4*B
  · simp only [sharedLaneWord,if_neg out,if_neg low,if_pos eq]
  have miss : f-(4*B+1)≠b := by dsimp [sharedCacheField] at no; omega
  have top : f<5*B+1 := hf
  simp only [sharedLaneWord,if_neg out,if_neg low,if_neg eq,if_pos top,retireLocalCache,if_neg miss]

theorem result (hrepair : InstalledBankRepairSpec) : EraseBankFirstRepairSpec := by
  intro R B b e w P ω s start cells st
  dsimp only; intro hw hb found pc code d0
  let q := directorySlot (s.mem 6).toNat
  let i := st.pages.idxOf q+1
  let after := cells.update (b,(s.mem 6).toNat) (s.mem 10)
  let n := st.pages.length
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let stride := sharedBankStride B
  let base := sharedBankBase R B
  let cache := retireLocalCache st.pages after st.cache b i
  let c := sharedCacheField B b
  let x := repair R B b (row R B)
  have le : i ≤ n := List.idxOf_lt_length_of_mem (show q∈st.pages from found)
  have nl := nbound st.live
  have cap : bankFits (sharedBankGuard R B) w n := by
    have m := Nat.mul_le_mul_left (sharedBankGuard R B+1) (show n+1≤cells.support.card+1 by dsimp [n]; omega)
    have h := st.capacity; unfold bankFits at h ⊢; omega
  have ms : 4*b+2<stride := by dsimp [stride,sharedBankStride]; omega
  have cs : c<stride := by dsimp [c,stride,sharedBankStride,sharedCacheField]; omega
  have key (j : ℕ) (jp : 0<j) (jl : j≤n) :
      sharedRowKeys after st.pages b j<2^w ∧ st.cache b j<2^w ∧ start.mem (F j (4*b+2))=BitVec.ofNat w (sharedRowKeys after st.pages b j) :=
    ⟨keyBound s cells st b _ _ (s.mem 6).isLt b j,(st.bounded b hb j jp jl).2,
      (d0.arena j jp _ ms).trans (keyWord after st.pages st.cache hb jp jl)⟩
  have caches (j : ℕ) (jp : 0<j) : start.mem (F j c)=tournamentCacheWord w n (st.cache b) j :=
    (d0.arena j jp _ cs).trans (cacheWord after st.pages st.cache hb jp)
  have h := hrepair R B b (row R B) hb P e w ω start n i (sharedRowKeys after st.pages b) (st.cache b)
    hw le cap pc d0.rowWord code key caches
  let t := x.size-29+29*(tournamentPath i).length+2
  let d := run P ω start t
  change d.pc=e+x.size ∧
    (∀j,0<j → d.mem (F j c)=tournamentCacheWord w n (refreshTournament n (sharedRowKeys after st.pages b) (st.cache b) i) j) ∧
    (∀a,a∉installedRepairTemps → (∀j∈tournamentPath i,a≠F j c) → d.mem a=start.mem a) ∧
    (∀u<t,e≤(run P ω start u).pc ∧ (run P ω start u).pc<e+x.size) at h
  obtain ⟨done,cacheOut,frame,range⟩ := h
  have raw (j : ℕ) (jp : 0<j) (f : ℕ) (hf : f<stride) : d.mem (F j f)=sharedLaneWord B st.pages after cache j f := by
    by_cases target : f=c
    · subst f
      have rhs := cacheWord after st.pages cache hb jp
      change sharedLaneWord B st.pages after cache j c=tournamentCacheWord w n (cache b) j at rhs
      rw [rhs]; simpa only [cache,retireLocalCache,if_pos rfl,if_true] using cacheOut j jp
    · rw [otherFields after st.pages st.cache hf target]
      apply (frame (F j f) ?_ ?_).trans (d0.arena j jp f hf)
      · have ge : 32 ≤ F j f := by dsimp [F,sharedBankBase,packedPageField]; omega
        simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
      · exact fun a _ eq => target ((sameField hf cs).mp eq).2
  have high (j : ℕ) : 2*base ≤ F j c := by dsimp [F,base,packedPageField]; omega
  have ge : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have kept (a : ℕ) (lo : 28≤a) (up : a<2*base) : d.mem a=start.mem a := by
    apply frame
    · simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    · intro j _; have := high j; omega
  have sentinel (f : ℕ) (hf : f<stride) : d.mem (F 0 f)=start.mem (F 0 f) := by
    apply frame
    · have z : 32 ≤ F 0 f := by dsimp [F,sharedBankBase,packedPageField]; omega
      simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    · intro j hj eq
      have zero := ((sameField hf cs).mp eq).1
      have pos := pathPositive i j hj; omega
  have dir (a : ℕ) (odd : a%2=1) : d.mem a=s.mem a := by
    apply (frame a ?_ ?_).trans (d0.directory a odd)
    · simp only [installedRepairTemps,Finset.mem_insert,Finset.mem_singleton]; omega
    · intro j _
      have z : F j c%2=0 := by simp [F,packedPageField]
      omega
  have two : 2<stride ∧ 3<stride := by dsimp [stride,sharedBankStride]; omega
  refine ⟨t,?_,done,?_,range⟩
  · change t≤x.size+29*(tournamentPath i).length+2; dsimp [t]; omega
  · refine ⟨(sentinel 2 two.1).trans d0.rowWord,(congrArg BitVec.toNat (sentinel 3 two.2)).trans d0.bucketWord,
      (kept 28 (by decide) (by omega)).trans d0.sizeWord,(kept 30 (by decide) (by omega)).trans d0.pageWord,
      ?_,dir,raw,?_,?_⟩
    · intro a ha
      apply (kept _ ?_ ?_).trans (d0.counts a ha) <;> dsimp [base,sharedBankBase,packedCountReg,packedCoreReg] <;> omega
    · intro a ha
      apply (kept _ ?_ ?_).trans (d0.core a ha) <;> dsimp [base,sharedBankBase,packedCoreReg] <;> omega
    · intro f hf f2 f3; exact (sentinel f hf).trans (d0.sentinel f hf f2 f3)

end BankEraseProof.First

namespace BankEraseProof.Complete

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem forward {w} {P : Program} {ω : ℕ → BitVec w} (s : Config w) (a b : ℕ) :
    run P ω s (a+b)=run P ω (run P ω s a) b := by
  rw [Nat.add_comm a b,run,Function.iterate_add_apply]
  rfl

private theorem leftCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P start X := by
  intro i hi
  rw [h _ (by simp; omega),List.getElem?_append_left hi]

private theorem rightCode {P X Y : Program} {start : ℕ} (h : PackedCodeAt P start (X++Y)) :
    PackedCodeAt P (start+X.length) Y := by
  intro i hi
  rw [Nat.add_assoc,h _ (by simpa using hi),List.getElem?_append_right (by omega)]
  simp

private theorem sameField {base stride i j f g} (hf : f < stride) (hg : g < stride) :
    packedPageField base stride i f=packedPageField base stride j g ↔ i=j ∧ f=g := by
  constructor
  · intro eq
    have e : stride*i+f=stride*j+g := by unfold packedPageField at eq; nlinarith only [eq]
    have m := congrArg (·%stride) e
    have same : f=g := by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg] using m
    have sec := congrArg (·/stride) e
    have pos : 0 < stride := by omega
    exact ⟨by simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hg,Nat.add_zero] using sec,same⟩
  · rintro ⟨rfl,rfl⟩; rfl

private theorem slot_odd (k : ℕ) : directorySlot k %2 = 1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem chunkSize (R B : ℕ) (g : Bool) (b done : ℕ) :
    (chunk R B g b done).size=(chunk R B g b 0).size := rfl

private theorem codeBound (R B : ℕ) (g : Bool) (b e done : ℕ) (hb : b<B) :
    (code R B g b e done).length ≤ span R B := by
  have upper : max (chunk R B true b 0).size (chunk R B false b 0).size ≤ span R B :=
    Finset.le_sup (f:=fun a => max (chunk R B true a 0).size (chunk R B false a 0).size) (Finset.mem_range.mpr hb)
  rw [code,(chunk R B g b done).length,chunkSize]
  cases g
  · exact (le_max_right _ _).trans upper
  · exact (le_max_left _ _).trans upper

private theorem path_bound (h i : ℕ) (hi : i < 2^h) : (tournamentPath i).length ≤ h := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [tournamentPath]
  | succ h ih =>
    by_cases hz : i = 0
    · simp [hz,tournamentPath]
    · have hq : i/2 < 2^h := by rw [pow_succ] at hi; omega
      rw [tournamentPath, dif_neg hz,List.length_cons]
      exact Nat.succ_le_succ (ih _ hq)

private theorem nbound {w} {c : (ℕ × ℕ) →₀ BitVec w} {pages} (h : LiveDirectoryPages c pages) :
    pages.length ≤ c.support.card := by
  calc
    _ = pages.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ _ := h.2 ▸ Finset.card_image_le

private structure FinalImage {w} (R B b : ℕ) (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w)
    (st : SharedBankStorage R B w cells s.mem) : Prop where
  sizeWord : d.mem 28=BitVec.ofNat w (cells.update (b,(s.mem 6).toNat) (s.mem 10)).support.card
  pageWord : d.mem 30=BitVec.ofNat w (afterBankPages B cells st.pages b (s.mem 6).toNat (s.mem 10)).length
  counts : ∀a<B,d.mem (packedCountReg R a)=BitVec.ofNat w (bankPopulation (cells.update (b,(s.mem 6).toNat) (s.mem 10)) a)
  directory : ∀a,a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber (afterBankPages B cells st.pages b (s.mem 6).toNat (s.mem 10)) a
  arena : ∀j,0<j → ∀f,f<sharedBankStride B → d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) j f)=
    sharedLaneWord B (afterBankPages B cells st.pages b (s.mem 6).toNat (s.mem 10))
      (cells.update (b,(s.mem 6).toNat) (s.mem 10)) (afterBankCache B cells st.pages st.cache b (s.mem 6).toNat (s.mem 10)) j f
  core : ∀a<R,d.mem (packedCoreReg a)=s.mem (packedCoreReg a)
  sentinel : ∀f,f<sharedBankStride B → f≠2 → f≠3 → f≠4*B → f≠4*B+1 →
    d.mem (packedPageField (sharedBankBase R B) (sharedBankStride B) 0 f)=0

private theorem stillImage {w R B b} (s d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let i := st.pages.idxOf q+1
    let after := cells.update (b,k) (s.mem 10)
    q∈st.pages → bankPageOccupied B after q=true →
    EraseBankState R B b s d cells st (retireLocalCache st.pages after st.cache b i) → FinalImage R B b s d cells st := by
  dsimp only; intro found occupied h
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let i := st.pages.idxOf q+1
  let v := s.mem 10
  let after := cells.update (b,k) v
  have pq : afterBankPages B cells st.pages b k v=st.pages := by
    change (if q∈st.pages then if bankPageOccupied B after q then _ else _ else _)=st.pages
    rw [if_pos found,if_pos occupied]
  have cq : afterBankCache B cells st.pages st.cache b k v=retireLocalCache st.pages after st.cache b i := by
    funext a
    change (if q∈st.pages then if bankPageOccupied B after q then _ else _ else _)=_
    rw [if_pos found,if_pos occupied]; rfl
  refine ⟨h.sizeWord,?_,h.counts,?_,?_,h.core,fun f hf f2 f3 _ _ => h.sentinel f hf f2 f3⟩
  · change d.mem 30=BitVec.ofNat w (afterBankPages B cells st.pages b k v).length; rw [pq]; exact h.pageWord
  · intro a ha; change _=2*sharedBankStride B*pageNumber (afterBankPages B cells st.pages b k v) a
    rw [pq,h.directory a ha]; exact st.directory a ha
  · intro j jp f hf
    change _=sharedLaneWord B (afterBankPages B cells st.pages b k v) after (afterBankCache B cells st.pages st.cache b k v) j f
    rw [pq,cq]; exact h.arena j jp f hf

private theorem retiredImage {w R B b} (hb : b<B) (s start d : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (cache : ℕ → ℕ → ℕ) (ss : EraseBankState R B b s start cells st cache) :
    let k := (s.mem 6).toNat
    let L := afterBankPages B cells st.pages b k (s.mem 10)
    let C := afterBankCache B cells st.pages st.cache b k (s.mem 10)
    let after := cells.update (b,k) (s.mem 10)
    let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
    d.mem 30=BitVec.ofNat w L.length →
    (∀ a, a%2=1 → (d.mem a).toNat=2*sharedBankStride B*pageNumber L a) →
    (∀ j, 0<j → ∀ f, f<sharedBankStride B → d.mem (F j f)=sharedLaneWord B L after C j f) →
    (∀ a, 28≤a → a%2=0 → a≠30 → a≠last R B → a≠parent R B →
      (∀ j, 0<j → ∀ f,f<sharedBankStride B → a≠F j f) → d.mem a=start.mem a) → FinalImage R B b s d cells st := by
  dsimp only; intro pages dir arena frame
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  let F := packedPageField base stride
  let l := last R B
  let p := parent R B
  have high (j f : ℕ) : 2*base ≤ F j f := by dsimp [F,packedPageField]; omega
  have g : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have ll : 2*base ≤ l := high 0 (4*B)
  have pl : 2*base ≤ p := high 0 (4*B+1)
  have kept (a : ℕ) (lo : 28≤a) (ev : a%2=0) (nt : a≠30) (up : a<2*base) : d.mem a=start.mem a := by
    apply frame _ lo ev nt (by change a≠l; omega) (by change a≠p; omega)
    intro j _ f _; change a≠F j f; have := high j f; omega
  have ls : 4*B<stride ∧ 4*B+1<stride := by dsimp [stride,sharedBankStride]; omega
  refine ⟨(kept 28 (by decide) (by decide) (by decide) (by omega)).trans ss.sizeWord,pages,?_,dir,arena,?_,?_⟩
  · intro a ha
    apply (kept _ ?_ (by simp [packedCountReg,packedCoreReg]) ?_ ?_).trans (ss.counts a ha) <;>
      dsimp [base,sharedBankBase,packedCountReg,packedCoreReg] <;> omega
  · intro a ha
    apply (kept _ ?_ (by simp [packedCoreReg]) ?_ ?_).trans (ss.core a ha) <;> dsimp [base,sharedBankBase,packedCoreReg] <;> omega
  · intro f hf f2 f3 fl fp
    have low := high 0 f
    have nl : F 0 f≠l := fun eq => fl ((sameField hf ls.1).mp eq).2
    have np : F 0 f≠p := fun eq => fp ((sameField hf ls.2).mp eq).2
    apply (frame (F 0 f) (by omega) (by simp [F,packedPageField]) (by omega) nl np ?_).trans (ss.sentinel f hf f2 f3)
    intro j jp g hg eq; have z := ((sameField hf hg).mp eq).1; omega

private theorem afterFinish {w R B b} (hw : 0<w) (hb : b<B) (hplan : SharedBankWritePlanSpec)
    (s mid final : Config w) (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem)
    (image : FinalImage R B b s mid cells st) :
    let k := (s.mem 6).toNat
    let after := cells.update (b,k) (s.mem 10)
    bankFits (sharedBankGuard R B) w after.support.card →
    final.mem (row R B)=0 → final.mem (bucket R B)=0 → final.mem (last R B)=0 → final.mem (parent R B)=0 →
    (∀a,a≠row R B → a≠bucket R B → a≠last R B → a≠parent R B → final.mem a=mid.mem a) →
    Nonempty (SharedBankStorage R B w after final.mem) ∧ ∀a<R,final.mem (packedCoreReg a)=s.mem (packedCoreReg a) := by
  dsimp only; intro cap zr zq zl zp fr
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let F := packedPageField (sharedBankBase R B) (sharedBankStride B)
  let base := sharedBankBase R B
  let stride := sharedBankStride B
  have high (f : ℕ) : 2*base ≤ F 0 f := by dsimp [base,F,packedPageField]; omega
  have ge : 32 ≤ 2*base := by dsimp [base,sharedBankBase]; omega
  have kept (a : ℕ) (h : a<2*base) : final.mem a=mid.mem a := by
    have off (f : ℕ) : a≠F 0 f := by have := high f; omega
    exact fr a (off 2) (off 3) (off (4*B)) (off (4*B+1))
  have ok : 2<stride ∧ 3<stride ∧ 4*B<stride ∧ 4*B+1<stride := by dsimp [stride,sharedBankStride]; omega
  have plan := (hplan R B w cells s.mem st b k v hb (s.mem 6).isLt hw).2.2.2.2.2.2
  obtain ⟨st',_,_⟩ := plan final.mem cap ((kept 28 (by omega)).trans image.sizeWord) ((kept 30 (by omega)).trans image.pageWord)
    (fun a ha => (kept _ (by dsimp [base,sharedBankBase,packedCountReg,packedCoreReg]; omega)).trans (image.counts a ha))
    (fun a ha => by
      have off (f : ℕ) : a≠F 0 f := by
        have z : F 0 f%2=0 := by simp [F,packedPageField]
        omega
      rw [fr a (off 2) (off 3) (off (4*B)) (off (4*B+1))]; exact image.directory a ha)
    (fun j f hf => by
      by_cases zero : j=0
      · subst j
        simp only [sharedLaneWord,true_or,if_true]
        by_cases f2 : f=2
        · subst f; exact zr
        by_cases f3 : f=3
        · subst f; exact zq
        by_cases fl : f=4*B
        · subst f; exact zl
        by_cases fp : f=4*B+1
        · subst f; exact zp
        have off (g : ℕ) (hg : g<stride) (h : f≠g) : F 0 f≠F 0 g := fun eq => h ((sameField hf hg).mp eq).2
        exact (fr _ (off _ ok.1 f2) (off _ ok.2.1 f3) (off _ ok.2.2.1 fl) (off _ ok.2.2.2 fp)).trans
          (image.sentinel f hf f2 f3 fl fp)
      · have off (g : ℕ) (hg : g<stride) : F j f≠F 0 g := fun eq => zero ((sameField hf hg).mp eq).1
        exact (fr _ (off _ ok.1) (off _ ok.2.1) (off _ ok.2.2.1) (off _ ok.2.2.2)).trans (image.arena j (by omega) f hf))
  exact ⟨⟨st'⟩,fun a ha => (kept _ (by dsimp [base,sharedBankBase,packedCoreReg]; omega)).trans (image.core a ha)⟩
private theorem arms {R B b e w} (hw : 2≤w) (hb : b<B) (hrepair : EraseBankFirstRepairSpec)
    (htail : BankRetirementTailSpec) (P : Program) (ω : ℕ → BitVec w) (s pre : Config w)
    (cells : (ℕ×ℕ) →₀ BitVec w) (st : SharedBankStorage R B w cells s.mem) :
    let k := (s.mem 6).toNat
    let q := directorySlot k
    let n := st.pages.length
    let after := cells.update (b,k) (s.mem 10)
    let E := eraseKeepEntry R B b e
    let D := eraseDropEntry R B b e
    let J := eraseJoin R B b e
    let N := repair R B b (row R B)
    let Y := retire R B b
    q∈st.pages → EraseBankState R B b s pre cells st st.cache →
    pre.pc=(if bankPageOccupied B after q then E else D) →
    PackedCodeAt P E (N.emit E) → P[E+N.size]?=some (.jmp J) → PackedCodeAt P D (Y.emit D) →
    ∃ t : ℕ, t≤J-E+(2*B+1)*(29*Nat.clog 2 (n+2)+2) ∧
      let d := run P ω pre t
      d.pc=J ∧ FinalImage R B b s d cells st ∧
      ∀u<t,E≤(run P ω pre u).pc ∧ (run P ω pre u).pc<J := by
  dsimp only; intro found state pc keepCode skip dropCode
  let k := (s.mem 6).toNat
  let q := directorySlot k
  let n := st.pages.length
  let i := st.pages.idxOf q+1
  let after := cells.update (b,k) (s.mem 10)
  let N := repair R B b (row R B)
  let Y := retire R B b
  let T := retireTail R B
  let E := eraseKeepEntry R B b e
  let D := eraseDropEntry R B b e
  let J := eraseJoin R B b e
  let L := Nat.clog 2 (n+2)
  have iLe : i ≤ n := List.idxOf_lt_length_of_mem (show q∈st.pages from found)
  have bound := Nat.le_pow_clog (b:=2) (by decide) (n+2)
  have path : (tournamentPath i).length ≤ L := path_bound L i (by dsimp [L]; omega)
  have keepEnd : E+N.size+1=D := rfl
  have yesEnd : D+Y.size=J := rfl
  have ySize : Y.size=N.size+T.size := rfl
  have room : 29*L+2 ≤ (2*B+1)*(29*L+2) := Nat.le_mul_of_pos_left _ (by omega)
  by_cases occ : bankPageOccupied B after q=true
  · have beginPC : pre.pc=E := by change pre.pc=(if bankPageOccupied B after q then E else D) at pc; rwa [if_pos occ] at pc
    obtain ⟨t,tBound,tPC,ready,safe⟩ := hrepair R B b E w P ω s pre cells st hw hb found beginPC keepCode state
    let d := run P ω pre t
    let jumped : Config w := {d with pc:=J}
    have jump : step P ω d=jumped := by
      have atEnd : d.pc=E+N.size := tPC
      change P[E+N.size]?=some (.jmp J) at skip
      simp only [step,atEnd,skip,jumped]
    have image := stillImage s d cells st found occ ready
    have result : run P ω pre (t+1)=jumped := by rw [forward]; exact jump
    change t≤N.size+29*(tournamentPath i).length+2 at tBound
    refine ⟨t+1,?_,?_,?_,?_⟩
    · change t+1≤J-E+(2*B+1)*(29*L+2); omega
    · rw [result]
    · rw [result]; exact ⟨image.sizeWord,image.pageWord,image.counts,image.directory,image.arena,image.core,image.sentinel⟩
    · intro u hu; by_cases earlier : u<t
      · obtain ⟨lo,up⟩ := safe u earlier
        change (run P ω pre u).pc<E+N.size at up; exact ⟨lo,by omega⟩
      · have : u=t := by omega
        rw [this]; have endPC : (run P ω pre t).pc=E+N.size := tPC
        change E≤(run P ω pre t).pc ∧ (run P ω pre t).pc<J; omega
  · have empty : bankPageOccupied B after q=false := Bool.eq_false_iff.mpr occ
    have beginPC : pre.pc=D := by change pre.pc=(if bankPageOccupied B after q then E else D) at pc; rwa [if_neg occ] at pc
    have full : PackedCodeAt P D (N.emit D++T.emit (D+N.size)) := dropCode
    have tailCode : PackedCodeAt P (D+N.size) (T.emit (D+N.size)) := by simpa only [N.length] using rightCode full
    obtain ⟨t0,time0,pc0,state0,safe0⟩ := hrepair R B b D w P ω s pre cells st hw hb found beginPC (leftCode full) state
    let mid := run P ω pre t0
    obtain ⟨t1,time1,pc1,pages,dir,arena,frame,safe1⟩ := htail R B b (D+N.size) w P ω s mid cells st
      hw hb found empty state0 pc0 tailCode
    let z := run P ω mid t1
    have image := retiredImage hb s mid z cells st _ state0 pages dir arena frame
    have result : run P ω pre (t0+t1)=z := forward _ _ _
    change t0≤N.size+29*(tournamentPath i).length+2 at time0
    change t1≤T.size+2*B*(29*L+2) at time1
    refine ⟨t0+t1,?_,?_,?_,?_⟩
    · change t0+t1≤J-E+(2*B+1)*(29*L+2)
      rw [Nat.add_mul,one_mul]; omega
    · rw [result]; change z.pc=J
      change z.pc=D+N.size+T.size at pc1; omega
    · rw [result]; exact image
    · intro u hu
      change E≤(run P ω pre u).pc ∧ (run P ω pre u).pc<J
      by_cases first : u<t0
      · obtain ⟨lo,up⟩ := safe0 u first
        change (run P ω pre u).pc<D+N.size at up; omega
      · let j := u-t0
        have eq : u=t0+j := by dsimp [j]; omega
        have l : j<t1 := by omega
        obtain ⟨lo,up⟩ := safe1 j l
        change D+N.size ≤ (run P ω mid j).pc at lo
        change (run P ω mid j).pc<D+N.size+T.size at up
        rw [eq,forward]; change E ≤ (run P ω mid j).pc ∧ (run P ω mid j).pc<J; omega
private theorem codeLength (R B b e done : ℕ) : e+(code R B false b e done).length=eraseJoin R B b e+5 := by
  rw [code,(chunk R B false b done).length]
  let I := identify R B
  let C := counterUpdate R b false
  let U := payloadUpdate R B b
  let X := RelocatableBankBlock.literal 8 (2*sharedBankBase R B)
  let S := (bankPageScanBlock B).length
  let N := repair R B b (row R B)
  let Y := retire R B b
  change e+((I.size+(C.size+(U.size+(X.size+(S+((3+(2+N.size+Y.size))+0))))))+5)=
    (e+I.size+C.size+U.size+X.size+S+4+N.size+1+Y.size)+5
  omega

private theorem ticks {R B b e done : ℕ} (hb : b<B) (t0 t1 n M : ℕ) (hn : n≤M)
    (start : e+t0=eraseKeepEntry R B b e)
    (time : t1≤eraseJoin R B b e-eraseKeepEntry R B b e+(2*B+1)*(29*Nat.clog 2 (n+2)+2)) :
    ((t0+t1+5:ℕ):ℝ)≤timeFactor R B*((Nat.clog 2 (M+2):ℝ)+1) := by
  let L := Nat.clog 2 (M+2)
  let J := eraseJoin R B b e
  let E := eraseKeepEntry R B b e
  let X := span R B
  let H := 10*(B+1)*(X+1)
  have length := codeLength R B b e done
  have prog := codeBound R B false b e done hb
  have sep : E+1≤J := by dsimp [E,J,eraseJoin,eraseDropEntry]; omega
  have front : e+4≤E := by dsimp [E,eraseKeepEntry,eraseTestEntry]; omega
  change e+(code R B false b e done).length=J+5 at length
  change (code R B false b e done).length≤X at prog
  change e+t0=E at start
  have spanLarge : 10≤X := by omega
  have slope : 29*(2*B+1)≤H := by dsimp [H]; nlinarith only [Nat.mul_le_mul_left B spanLarge,spanLarge]
  have intercept : X+2*(2*B+1)≤H := by dsimp [H]; nlinarith only [Nat.zero_le (B*X)]
  have l := Nat.clog_mono_right 2 (show n+2≤M+2 by omega)
  change Nat.clog 2 (n+2) ≤ L at l
  have mono := Nat.mul_le_mul_left (2*B+1) (show 29*Nat.clog 2 (n+2)+2≤29*L+2 by omega)
  have extend : t1≤J-E+(2*B+1)*(29*L+2) :=
    time.trans (Nat.add_le_add_left mono _)
  have factor : (2*B+1)*(29*L+2)=(29*(2*B+1))*L+2*(2*B+1) := by ring
  rw [factor] at extend
  have bump := Nat.mul_le_mul_right L slope
  have cost : t0+t1+5≤H*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  change ((t0+t1+5:ℕ):ℝ) ≤ (H:ℝ)*((L:ℝ)+1)
  exact_mod_cast cost

theorem result (hentry : InstalledEraseEntrySpec) (hrepair : EraseBankFirstRepairSpec) (htail : BankRetirementTailSpec)
    (hmeta : InstalledBankMetadataSpec) (hplan : SharedBankWritePlanSpec) (R B : ℕ) : Successful R B false := by
  intro b hb P e done w ω s cells hw pc st link _
  dsimp only; intro _ mode cap
  obtain ⟨old,zero⟩ := (show cells (b,(s.mem 6).toNat)≠0 ∧ s.mem 10=0 from mode)
  let E := eraseKeepEntry R B b e
  let J := eraseJoin R B b e
  let S := (code R B false b e done).length
  have info := hentry R B b e done w P ω s cells st (by omega) hb pc link old zero
  obtain ⟨found,keep,skip,retire,finishAt,t0,time0,branchPC,state,early⟩ := info
  let pre := run P ω s t0
  obtain ⟨t1,time1,armPC,image,during⟩ := arms (e:=e) hw hb hrepair htail P ω s pre cells st found state branchPC keep skip retire
  let post := run P ω pre t1
  obtain ⟨donePC,rowZero,bucketZero,lastZero,parentZero,clearFrame,late⟩ := hmeta.2.2 R B J done w P ω post armPC finishAt
  let final := run P ω post 5
  have runEnd : run P ω s (t0+t1+5)=final := by rw [forward,forward]
  have finalState := afterFinish (by omega) hb hplan s post final cells st image cap rowZero bucketZero lastZero parentZero clearFrame
  have endEq : e+S=J+5 := codeLength R B b e done
  have beginEq : e+t0=E := time0
  have sep : E≤J := by dsimp [E,J,eraseJoin,eraseDropEntry]; omega
  refine ⟨t0+t1+5,by omega,?_,?_,?_,?_,?_⟩
  · rw [runEnd]; exact donePC
  · rw [runEnd]; exact finalState.1
  · rw [runEnd]; exact finalState.2
  · intro j hj
    change e ≤ (run P ω s j).pc ∧ (run P ω s j).pc<e+S
    by_cases h0 : j<t0
    · rw [early j h0]; omega
    · let j1 := j-t0
      have u : j=t0+j1 := by dsimp [j1]; omega
      rw [u,forward]; change e ≤ (run P ω pre j1).pc ∧ (run P ω pre j1).pc<e+S
      by_cases h1 : j1<t1
      · obtain ⟨lo,up⟩ := during j1 h1
        change E≤(run P ω pre j1).pc at lo
        change (run P ω pre j1).pc<J at up; omega
      · let j2 := j1-t1
        have v : j1=t1+j2 := by dsimp [j2]; omega
        have small : j2<5 := by omega
        rw [v,forward]; change e ≤ (run P ω post j2).pc ∧ (run P ω post j2).pc<e+S
        rw [late j2 small]; omega
  · have nz := nbound st.live
    exact ticks (e:=e) (done:=done) hb t0 t1 st.pages.length _ (nz.trans (le_max_left _ _)) time0 time1

end BankEraseProof.Complete

open DynBrooks DynBrooks.PhysicalBankChanges

private theorem retirementDepth (u : ℕ) : (tournamentPath u).length ≤ Nat.clog 2 (u+2) := by
  let h := Nat.clog 2 (u+2)
  have room := Nat.le_pow_clog (b:=2) (by decide) (u+2)
  have bound (z : ℕ) : ∀j,j<2^z → (tournamentPath j).length≤z := by
    induction z with
    | zero =>
      intro j hj; have eq : j=0 := by simpa using hj
      simp [eq,tournamentPath]
    | succ z ih =>
      intro j hj; by_cases eq : j=0
      · simp [eq,tournamentPath]
      · rw [tournamentPath,dif_neg eq,List.length_cons]
        exact Nat.succ_le_succ (ih (j/2) (by rw [pow_succ] at hj; omega))
  exact bound h u (by dsimp [h]; omega)

theorem solution (hput : PackedPutSpec) (hrepair : TournamentRepairRAMSpec) (hclose : PackedPageReclamationSpec)
    (hstorage : SharedBankStorageSpec) (hminimum : RawBankPageMinimumSpec) (hscan : RawBankPageScanSpec)
    (hplan : SharedBankWritePlanSpec) : ∀ R B, Executes R B false := by
  intro R B
  have ops := BankEraseProof.Actions.result
  have metaInfo := BankEraseProof.Metadata.result
  have branches := BankEraseProof.Branches.result
  have payload := BankEraseProof.Payload.result hput hminimum
  have repair := BankEraseProof.Repair.result hrepair
  have allRepair := BankEraseProof.AllRepair.result repair
  have clear := BankEraseProof.Clear.result ops
  have compact := BankEraseProof.Compact.result ops BankEraseProof.Relocate.result
  have tail := BankEraseProof.Tail.result ops clear allRepair compact branches BankEraseProof.Layout.result hclose retirementDepth
  have first := BankEraseProof.First.result repair
  have start := BankEraseProof.Start.result metaInfo hstorage hplan
  have edited := BankEraseProof.Put.result payload (BankEraseProof.StableImage.result hplan)
  have enter := BankEraseProof.Entry.result start edited ops hscan branches
  exact BankEraseProof.Accounting.result BankEraseProof.Guard.result hstorage R B false
    (BankEraseProof.Complete.result enter first tail metaInfo hplan R B)

