-- Prove2me | Definitions.hex_64.hex_a4.Def_DynApproxIdx_Main_NativeAllQuerySides
-- name    : DynApproxIdx_Main_NativeAllQuerySides
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:36:25.638678+00:00
-- url     : https://prove2.me/theorems/64a4cbbe-f72a-5090-9915-df807770e9b5
-- title:
--   Traverse all requested symbol identifiers and materialize their partition bits
-- statement:
--   A bounded random word-RAM loop reads compact packets in order and materializes each requested bit. Its exact cursor, cache and journal agree with the chronological visit function, including repeated identifiers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Partition preparation for shared substring recompression.

import Definitions.hex_f5.hex_0a.Def_DynApproxIdx_Main_NativeReadSideBatchStep

namespace DynApproxIdx.Main.NativeAllQuerySides
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeReadSideBatch

structure Final where
  cache : Cache
  coins : ℕ
  log : List ℕ

/-- Cache examination and journal entries follow the physical left-to-right
packet order. The underlying word cursor advances only on a two-cache miss. -/
def visit {w : ℕ} (p : Planes) (perm : Cache) (ω : ℕ→BitVec w) : List ℕ → Cache → ℕ → Final
  | [], temp, coin => ⟨temp,coin,[]⟩
  | id::ids, temp, coin =>
    let a:=perm id
    let t:=temp id
    let prior:=a.or t
    let val:=chosen prior (ω coin)
    let next:=if a.isSome then temp else Function.update temp id (some val)
    let rest:=visit p perm ω ids next (coin+draws prior)
    ⟨rest.cache,rest.coins,extra p id a.isSome t.isSome++rest.log⟩

def packAt {w : ℕ} (m : ℕ→BitVec w) (cursor : ℕ) : List ℕ → Prop
  | [] => True
  | id::ids => (m cursor).toNat=id ∧ packAt m (cursor+3) ids

def Setup {w : ℕ} (p : Planes) (dst cursor limit top : ℕ) (s : Config w) :=
  (s.mem 40).toNat=p.persistentSide ∧ (s.mem 41).toNat=p.persistentFlag ∧ (s.mem 42).toNat=p.querySide ∧
  (s.mem 43).toNat=p.queryFlag ∧ (s.mem 57).toNat=cursor ∧ (s.mem 58).toNat=limit ∧ (s.mem 59).toNat=dst ∧ (s.mem 60).toNat=top

def changed := NativeReadSideBatch.changedRegs

def Result {w : ℕ} (p : Planes) (dst limit top pc : ℕ) (ids : List ℕ) (perm : Cache) (v : Final) (s d : Config w) (N : ℕ) :=
  d.pc=endAt pc ∧ Setup p dst limit limit (top+v.log.length) d ∧ d.coinPos=v.coins ∧
  cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
  logAt top v.log (observe d).mem ∧
  (∀i∈ids,∃b,(perm i).or (v.cache i)=some b ∧ d.mem (dst+i)=word b) ∧
  d.input=s.input ∧ d.output=s.output ∧
  (∀i,128 ≤ i → (∀a∈ids,i≠dst+a) → (i < top ∨ top+v.log.length ≤ i) → i∉v.log → d.mem i=s.mem i) ∧
  (∀i,i<64 → i∉changed → d.mem i=s.mem i)

def Spec := ∀ (σ w N base cursor limit top pc dst : ℕ) (ids : List ℕ) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  0<w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w → 8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w → base ≤ 2^w →
  Layout (cap σ) N base p → (∀id∈ids,id<N) → base ≤ top → top+2*ids.length < cap σ → 128 ≤ dst → dst+N ≤ cursor →
  cursor+3*ids.length=limit → limit ≤ p.persistentSide → 2*limit < 2^w →
  At P pc (NativeReadSideBatch.code pc) → s.pc=pc → Setup p dst cursor limit top s → packAt s.mem cursor ids →
  cached s.mem p.persistentSide p.persistentFlag N perm → cached s.mem p.querySide p.queryFlag N temp →
  let v:=visit p perm ω ids temp s.coinPos
  ∃ k,k ≤ charge*ids.length+3 ∧ let d:=run P ω s k
    Result p dst limit top pc ids perm v s d N ∧
    (∀j<k,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ k,usedCells (run P ω s j) ≤ usedCells s+↑k+↑(7*ids.length)
end DynApproxIdx.Main.NativeAllQuerySides


