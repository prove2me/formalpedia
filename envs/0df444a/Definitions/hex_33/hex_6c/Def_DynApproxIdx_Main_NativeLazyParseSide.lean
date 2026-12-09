-- Prove2me | Definitions.hex_33.hex_6c.Def_DynApproxIdx_Main_NativeLazyParseSide
-- name    : DynApproxIdx_Main_NativeLazyParseSide
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T22:03:16.618899+00:00
-- url     : https://prove2.me/theorems/336c3611-79d6-5757-820f-5c63e69b03e4
-- title:
--   Lazy shared round-partition bits in two word-RAM planes
-- statement:
--   In eight machine instructions, a cached side lookup returns the previous bit with no access to the coin tape. A fresh lookup consumes one independent uniform word, extracts its low bit, and stores the bit and its initialized flag in ten instructions. The result updates exactly one cache entry, preserves all caller memory and coin positions except those explicitly named, and its nonzero memory at every prefix is bounded by the initial usage plus the five scratch registers and up to two cache cells. The low bit of each uniform positive-width word is exactly uniform on Bool.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized half-compression partitions for dynamically interned canonical signatures.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
import Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting

namespace DynApproxIdx.Main.NativeLazyParseSide
open DynBrooks RangeTree.RAM

abbrev Cache := ℕ → Option Bool
def word {w : ℕ} (b : Bool) : BitVec w := if b then 1 else 0
def low {w : ℕ} (z : BitVec w) := z.getLsbD 0
def chosen {w : ℕ} (known : Option Bool) (z : BitVec w) := known.getD (low z)
def draws : Option Bool→ℕ | some _=>0 | none=>1
def ticks : Option Bool→ℕ | some _=>8 | none=>10
def cell {w : ℕ} (m : ℕ→BitVec w) (s f : ℕ) : Option Bool→Prop
  | none=>m f=0 | some b=>m f=1 ∧ m s=word b
def cached {w : ℕ} (m : ℕ→BitVec w) (side flags N : ℕ) (known : Cache) := ∀i,i<N → cell m (side+i) (flags+i) (known i)
def scratch : Finset ℕ := {14,15,16,17,56}
def touched (s f : ℕ) (known : Option Bool) := match known with | some _=>scratch | none=>insert s (insert f scratch)

/-- Register 46 indexes the side plane, 47 indexes initialized flags and 55
holds the name. A miss consumes one random word and installs its low bit. -/
def code (pc : ℕ) : Program := [
  .add 14 46 55, .add 15 47 55, .one 16, .load 17 15, .sub 17 17 16, .bltz 17 (pc+8),
  .load 56 14, .jmp (pc+12), .coin 56, .band 56 56 16, .store 14 56, .store 15 16]

def NativeLazySideSpec : Prop :=
  ∀ (w pc side flags N id : ℕ) (known : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
    0<w → 128 ≤ side → side+N≤flags → flags+N≤2^w → id<N → At P pc (code pc) → c.pc=pc →
    (c.mem 46).toNat=side → (c.mem 47).toNat=flags → (c.mem 55).toNat=id → cached c.mem side flags N known →
    let prior:=known id
    let val:=chosen prior (ω c.coinPos)
    let footprint:=touched (side+id) (flags+id) prior
    let out:=run P ω c (ticks prior)
    out.pc=pc+12 ∧ out.mem 56=word val ∧ out.coinPos=c.coinPos+draws prior ∧
      cached out.mem side flags N (Function.update known id (some val)) ∧
      (∀ j ≤ ticks prior,let u:=run P ω c j
        u.input=c.input ∧ u.output=c.output ∧ c.coinPos≤u.coinPos ∧ u.coinPos≤c.coinPos+draws prior ∧
        (∀a,a∉footprint → u.mem a=c.mem a) ∧ u.written⊆c.written∪footprint ∧ usedCells u≤usedCells c+footprint.card) ∧
      ∀ j<ticks prior,let u:=run P ω c j
        pc≤u.pc ∧ u.pc<pc+12 ∧ ¬ IsCompleted P u

def FairWordSideSpec : Prop := ∀ w,0<w → (PMF.uniformOfFintype (BitVec w)).map low=PMF.uniformOfFintype Bool

end DynApproxIdx.Main.NativeLazyParseSide


