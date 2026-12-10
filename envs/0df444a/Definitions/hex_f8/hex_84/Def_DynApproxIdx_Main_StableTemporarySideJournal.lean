-- Prove2me | Definitions.hex_f8.hex_84.Def_DynApproxIdx_Main_StableTemporarySideJournal
-- name    : DynApproxIdx_Main_StableTemporarySideJournal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T13:45:46.832416+00:00
-- url     : https://prove2.me/theorems/f88405b6-4f37-5345-9aa2-5fac7ac71bdc
-- title:
--   Register frame for journaled random side lookup
-- statement:
--   Journaled lookup reads a persistent or temporary random-side choice, or draws one fresh bit and records its locations. It preserves all low registers outside its explicit scratch set. In particular a surrounding loop retains its input identifier and all three scan registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Adaptive random-side lookup for transient pattern and substring names.

import Definitions.hex_4b.hex_ba.Def_DynApproxIdx_Main_TemporarySideJournal

namespace DynApproxIdx.Main.TemporarySideJournal
open DynBrooks RangeTree.RAM

def lookupScratch : Finset ℕ := {46,47,60} ∪ NativeLazyParseSide.scratch

def StableLookupSpec : Prop :=
  ∀ (σ w N base id top pc : ℕ) (p : Planes) (perm temp : NativeLazyParseSide.Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
    0<w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w → base ≤ 2^w →
    Layout (cap σ) N base p → id<N → base ≤ top → top+2<cap σ →
    At P pc (lookupCode pc) → c.pc=pc → inputs p id top (observe c).mem →
    NativeLazyParseSide.cached c.mem p.persistentSide p.persistentFlag N perm → NativeLazyParseSide.cached c.mem p.querySide p.queryFlag N temp →
    let a:=perm id;let t:=temp id;let prior:=a.or t
    let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
    let added:=extra p id a.isSome t.isSome
    ∃ k,k ≤ (route.emit.size+2)*7+10 ∧ let d:=run P ω c k
      d.pc=pc+route.emit.size+12 ∧ d.mem 56=NativeLazyParseSide.word val ∧ d.coinPos=c.coinPos+NativeLazyParseSide.draws prior ∧
      NativeLazyParseSide.cached d.mem p.persistentSide p.persistentFlag N perm ∧
      NativeLazyParseSide.cached d.mem p.querySide p.queryFlag N (if a.isSome then temp else Function.update temp id (some val)) ∧
      (d.mem 60).toNat=top+added.length ∧ logAt top added (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ j,128 ≤ j → (j<top ∨ top+added.length ≤ j) → j∉added → d.mem j=c.mem j) ∧
      (∀ j,j<64 → j∉lookupScratch → d.mem j=c.mem j) ∧
      (∀ j<k,¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ k,usedCells (run P ω c j) ≤ usedCells c+k+7

end DynApproxIdx.Main.TemporarySideJournal


