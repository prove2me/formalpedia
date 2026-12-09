-- Prove2me | Definitions.hex_24.hex_01.Def_DynApproxIdx_Main_SnapshotTreeRAM
-- name    : DynApproxIdx_Main_SnapshotTreeRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:32:59.226257+00:00
-- url     : https://prove2.me/theorems/2401dced-a07e-5711-b18c-891eea63a522
-- title:
--   Native balanced reduction of compressed edit groups
-- statement:
--   A complete finite word-RAM program runs a linear-space ping-pong reduction. The pair block manages and clears count headers around the destructive scan merge. The outer loop doubles its stride, tracks the physical input and output slots and returns the sole final group.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Word-RAM realization of the balanced phase snapshot update.

import Definitions.hex_01.hex_90.Def_DynApproxIdx_Main_SnapshotScanArrays

namespace DynApproxIdx.Main
open DynBrooks

/-- A fixed-size group consists of its record count, its two-word records,
and zero-filled unused words. An empty group is physically zero. -/
structure ScanSlot {w : ℕ} (c : Config w) (a size : ℕ) (f : List TextScan) : Prop where
  fits : 1 + 2*f.length ≤ size
  count : c.mem a = BitVec.ofNat w f.length
  data : WordArray c (a+1) (TextScan.words f)
  slack : ∀ i, 1 + 2*f.length ≤ i → i < size → c.mem (a+i)=0

/-- Header pointers of the two source groups and their destination are in
16, 17 and 18. The two input headers and their bodies are physically erased. -/
def scanTreePair (entry done : ℕ) : Program :=
  [.one 1,.sub 0 1 1,.add 2 1 1,.add 3 2 1,
   .load 12 16,.store 16 0,.load 14 17,.store 17 0,
   .add 11 16 1,.add 13 17 1,.add 15 18 1] ++
  scanMergeArrays (entry+11) (entry+114) ++
  [.one 1,.sub 0 1 1,.add 2 1 1,
   .sub 10 15 18,.sub 10 10 1,.udiv 10 10 2,.store 18 10,.jmp done]

def SnapshotTreePairSpec : Prop :=
  ∀ (P : Program) (e done : ℕ),
    (∀ i < (scanTreePair e done).length, P[e+i]?=(scanTreePair e done)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (a b o s : ℕ) (f g : List TextScan),
    c.pc=e → c.mem 16=BitVec.ofNat w a → c.mem 17=BitVec.ofNat w b → c.mem 18=BitVec.ofNat w o →
    25 ≤ a → 25 ≤ b → 25 ≤ o →
    a+s+4 < 2^(w-1) → b+s+4 < 2^(w-1) → o+2*s+4 < 2^(w-1) →
    scanApart a s b s → scanApart a s o (2*s) → scanApart b s o (2*s) →
    ScanSlot c a s f → ScanSlot c b s g → ScanSlot c o (2*s) [] →
    (∀ x∈f++g, ScanCountFits w (some x)) →
    ∃ t, t ≤ 100*(1+f.length+g.length) ∧ let d:=run P η c t;
      d.pc=done ∧ d.mem 0=0 ∧ d.mem 1=1 ∧ ScanSlot d a s [] ∧ ScanSlot d b s [] ∧
      ScanSlot d o (2*s) (TextScan.merge f g) ∧
      (∀ i≥16, ¬inSpan a s i → ¬inSpan b s i → ¬inSpan o (2*s) i → d.mem i=c.mem i) ∧
      ∀ j ≤ t, let z:=run P η c j;
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        usedCells z ≤ usedCells c + (35+2*(f.length+g.length) : ℕ)

/-- Two alternating arenas of width 7·2^h words reduce a complete level of
edit plans at a time. Registers 20/21 hold the group width and arena width
in words, 22/23 hold the two bases, and 19 is the within-level offset. -/
def scanTreeLevels (e done : ℕ) : Program :=
  [.one 1,.sub 0 1 1,.sub 24 20 21,.bltz 24 (e+5),.jmp done,
   .add 19 0 0,.add 16 22 19,.add 17 16 20,.add 18 23 19] ++
  scanTreePair (e+9) (e+131) ++
  [.add 19 19 20,.add 19 19 20,.sub 24 19 21,.bltz 24 (e+6),
   .add 24 22 0,.add 22 23 0,.add 23 24 0,.add 20 20 20,.jmp e]

/-- Every input group occupies one stride, including zero-filled slack. -/
def ScanLayer {w : ℕ} (c : Config w) (a stride : ℕ) (fs : List (List TextScan)) : Prop :=
  ∀ i f, fs[i]?=some f → ScanSlot c (a+i*stride) stride f

/-- An empty reusable arena consists solely of zero words. -/
def ZeroRange {w : ℕ} (c : Config w) (a size : ℕ) := ∀ i < size, c.mem (a+i)=0

/-- Complete balanced reconstruction of the compressed forward scan. The result
is in the arena named by the returned pointer, and the other arena is cleared. -/
def SnapshotTreeLevelsSpec : Prop :=
  ∀ (P : Program) (e done : ℕ),
    (∀ i < (scanTreeLevels e done).length, P[e+i]?=(scanTreeLevels e done)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (a b height : ℕ) (fs : List (List TextScan)),
    let m:=2^height; let size:=7*m;
    c.pc=e → c.mem 20=BitVec.ofNat w 7 → c.mem 21=BitVec.ofNat w size →
    c.mem 22=BitVec.ofNat w a → c.mem 23=BitVec.ofNat w b →
    25 ≤ a → 25 ≤ b → a+size+4 < 2^(w-1) → b+size+4 < 2^(w-1) →
    scanApart a size b size → fs.length=m → ScanLayer c a 7 fs → ZeroRange c b size →
    (∀ f∈fs, ∀ x∈f, ScanCountFits w (some x)) →
    ∃ t, t ≤ 150*(1+size)*(height+1) ∧ let d:=run P η c t;
      let src:=if height%2=0 then a else b; let dst:=if height%2=0 then b else a;
      d.pc=done ∧ d.mem 22=BitVec.ofNat w src ∧ d.mem 23=BitVec.ofNat w dst ∧
      (TextScan.levels height fs).length=1 ∧
      ScanLayer d src size (TextScan.levels height fs) ∧ ZeroRange d dst size ∧
      (∀ i≥25, ¬inSpan a size i → ¬inSpan b size i → d.mem i=c.mem i) ∧
      ∀ j ≤ t, let z:=run P η c j;
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        usedCells z ≤ usedCells c+(70+3*size : ℕ)

end DynApproxIdx.Main


