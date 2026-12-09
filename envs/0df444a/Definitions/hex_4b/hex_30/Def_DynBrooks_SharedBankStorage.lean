-- Prove2me | Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage
-- name    : DynBrooks_SharedBankStorage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:02:43.530478+00:00
-- url     : https://prove2.me/theorems/4b30201d-7df6-5cc2-85b3-d8860ade0c44
-- title:
--   Exact common physical memory for the packed sparse-bank operations
-- statement:
--   For a source program with $R$ direct registers and $B$ banks, choose page base $16+R+B$ and stride $5B+1$. Every ordinary physical word outside the finite even register prefix has an exact meaning. Odd words are full-width directory pointers. Even rows contain parity payloads, raw per-bank local minima, the page bucket and position-dependent complemented subtree caches. The representation records all counts, the abstract tournament invariant and the signed address guard. It specifies the exact physical premises for a raw word-RAM repair loop plus initialization, register framing, reads and space.
-- source:
--   Original concrete physical representation for shared-page sparse-bank mutation. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_27.hex_8d.Def_DynBrooks_SharedPageTournaments
import Definitions.hex_26.hex_c9.Def_DynBrooks_PackedBankMutators
import Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM

namespace DynBrooks

open DynApproxIdx.Main

def sharedBankBase (R B : ℕ) : ℕ := 16+R+B
def sharedBankStride (B : ℕ) : ℕ := 5*B+1
def sharedBankGuard (R B : ℕ) : ℕ := 8*(sharedBankBase R B+sharedBankStride B+1)
def sharedCacheField (B b : ℕ) : ℕ := 4*B+1+b

/-- Each bank gets its two parity payloads and local unsigned minimum in the
page-owned prefix. Its subtree cache lies after the bucket header and stays at
its physical tree position. Row zero and every unused row are entirely zero. -/
def sharedLaneWord {w : ℕ} (B : ℕ) (pages : List ℕ) (cells : (ℕ × ℕ) →₀ BitVec w)
    (cache : ℕ → ℕ → ℕ) (row f : ℕ) : BitVec w :=
  if row=0 ∨ pages.length<row then 0 else
    let bucket := (pages[row-1]?).getD 0
    if f<4*B then
      if f%4<2 then cells (f/4,2*(bucket/2)+f%4) else
      if f%4=2 then BitVec.ofNat w (bankPageMinimum cells (f/4) bucket) else 0
    else if f=4*B then BitVec.ofNat w bucket else
      if f<5*B+1 then ~~~BitVec.ofNat w (cache (f-(4*B+1)) row) else 0

/-- Concrete joint memory for the packed compiler. Except for the finite even
register prefix, every physical memory word is specified by the directory and
the page fields. Counts are ordinary raw words. -/
structure SharedBankStorage (R B w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (mem : ℕ → BitVec w) where
  pages : List ℕ
  cache : ℕ → ℕ → ℕ
  live : LiveDirectoryPages cells pages
  keysFit : ∀ a∈cells.support, a.1<B ∧ a.2<2^w
  capacity : bankFits (sharedBankGuard R B) w cells.support.card
  valid : ∀ b<B, TournamentValid pages.length (sharedRowKeys cells pages b) (cache b)
  bounded : ∀ b<B, ∀ j, 0<j → j≤pages.length → sharedRowKeys cells pages b j<2^w ∧ cache b j<2^w
  sizeWord : mem 28=BitVec.ofNat w cells.support.card
  pageWord : mem 30=BitVec.ofNat w pages.length
  counts : ∀ b<B, mem (packedCountReg R b)=BitVec.ofNat w
    ((cells.support.filter (fun a => a.1=b)).image Prod.snd).card
  directory : ∀ a, a%2=1 → (mem a).toNat=2*sharedBankStride B*pageNumber pages a
  arena : ∀ row f, f<sharedBankStride B →
    mem (packedPageField (sharedBankBase R B) (sharedBankStride B) row f)=
      sharedLaneWord B pages cells cache row f

def sharedBankInvariant (R B : ℕ) : PackedMemPred :=
  fun w cells mem => Nonempty (SharedBankStorage R B w cells mem)

/-- Initial states, source-register frame, quantitative support, exact payload
and count readings, and the raw node and cache premises of the physical repair
loop all follow from this one shared state invariant. -/
def SharedBankStorageSpec : Prop :=
  (∀ R B w, bankFits (sharedBankGuard R B) w 0 →
    sharedBankInvariant R B w 0 (fun _ => 0)) ∧
  (∀ (R B w : ℕ) (cells : (ℕ × ℕ) →₀ BitVec w) (m m' : ℕ → BitVec w),
    sharedBankInvariant R B w cells m → (∀ a, ¬packedWorkingReg R a → m' a=m a) →
    sharedBankInvariant R B w cells m') ∧
  ∀ (R B w : ℕ) (c : BankConfig w) (d : Config w)
    (s : SharedBankStorage R B w c.cells d.mem),
    let base := sharedBankBase R B
    let stride := sharedBankStride B
    let n := s.pages.length
    BankPayloadView base B d c.cells ∧
    LeReal (usedCells d) (((base+stride+1 : ℕ) : ℝ)*(1+c.cells.support.card)) ∧
    (∀ b<B, d.mem (packedCountReg R b)=BitVec.ofNat w (bankKeys c b).card) ∧
    ∀ b<B,
      let keyBase := packedPageField base stride 0 (4*b+2)
      let cacheBase := packedPageField base stride 0 (sharedCacheField B b)
      n<2^(w-1) ∧ 0<2*stride ∧ 28≤keyBase ∧ 28≤cacheBase ∧
      keyBase+2*stride*n<2^w ∧ cacheBase+2*stride*(2*n+1)<2^w ∧
      (∀ x y, keyBase+2*stride*x≠cacheBase+2*stride*y) ∧
      (∀ j, 0<j → j≤n → sharedRowKeys c.cells s.pages b j<2^w ∧ s.cache b j<2^w ∧
        d.mem (keyBase+2*stride*j)=BitVec.ofNat w (sharedRowKeys c.cells s.pages b j)) ∧
      (∀ j, 0<j → d.mem (cacheBase+2*stride*j)=tournamentCacheWord w n (s.cache b) j) ∧
      ∀ non : (bankKeys c b).Nonempty,
        d.mem (cacheBase+2*stride) = ~~~BitVec.ofNat w ((bankKeys c b).min' non)

end DynBrooks


