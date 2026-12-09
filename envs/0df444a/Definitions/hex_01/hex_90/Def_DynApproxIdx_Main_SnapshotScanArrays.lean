-- Prove2me | Definitions.hex_01.hex_90.Def_DynApproxIdx_Main_SnapshotScanArrays
-- name    : DynApproxIdx_Main_SnapshotScanArrays
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:11:35.037122+00:00
-- url     : https://prove2.me/theorems/01905cbf-c342-5ee8-8e2f-8410374f2d28
-- title:
--   Physical arrays and a complete linear merge program for snapshot edit scans
-- statement:
--   Two adjacent input words encode each copy, deletion, or literal record. Guarded array dequeue and optional two-word append feed a finite native pair-merge loop; an explicit final drain clears unused source entries. Exact output, physical memory reclamation, pointer updates, and every-prefix space are part of the specification.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical array implementation of balanced snapshot reconstruction.

import Definitions.hex_6e.hex_b8.Def_DynApproxIdx_Main_SnapshotMergeRAM

namespace DynApproxIdx.Main
open DynBrooks

/-- The two-word record encoding used by the native snapshot passes. -/
def TextScan.value : TextScan → ℕ | .use _ n => n | .emit x => x

def TextScan.words (f : List TextScan) : List ℕ := f.flatMap fun x => [scanTag (some x), x.value]

def WordArray {w : ℕ} (c : Config w) (a : ℕ) (xs : List ℕ) : Prop :=
  ∀ i < xs.length, c.mem (a+i)=BitVec.ofNat w (xs[i]?.getD 0)

inductive ScanSide where | left | right deriving DecidableEq

def ScanSide.tag : ScanSide → ℕ | .left => 4 | .right => 6
def ScanSide.ptr : ScanSide → ℕ | .left => 11 | .right => 13

/-- Dequeue and physically clear two words from one input array. An empty input
sets its end tag without touching the old array or incrementing its pointer. -/
def takeScanFront (side : ScanSide) (entry target : ℕ) : Program :=
  let p:=side.ptr
  let t:=side.tag
  [.sub 10 (p+1) 1,.bltz 10 (entry+10),.add (p+1) 10 0,.load t p,.store p 0,.add p p 1,
   .load (t+1) p,.store p 0,.add p p 1,.jmp target,.add t 0 0,.jmp target]

/-- Append the optional result record to the output array. -/
def emitScanFront (target : ℕ) : Program :=
  [.sub 10 8 1,.bltz 10 target,.store 15 8,.add 15 15 1,.store 15 9,.add 15 15 1,.jmp target]

def inSpan (a n i : ℕ) : Prop := a ≤ i ∧ i < a+n
instance (a n i : ℕ) : Decidable (inSpan a n i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The native per-record array adapters expose their exact cell updates and
all-prefix frames. Unrelated sparse arrays may coexist in the same RAM. -/
def SnapshotScanArraySpec : Prop :=
  (∀ (side : ScanSide) (P : Program) (entry target : ℕ),
    (∀ i < 12, P[entry+i]?=(takeScanFront side entry target)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (a : ℕ) (f : List TextScan),
      c.pc=entry → c.mem 0=0 → c.mem 1=1 → c.mem side.ptr=BitVec.ofNat w a →
      c.mem (side.ptr+1)=BitVec.ofNat w f.length → WordArray c a (TextScan.words f) →
      16 ≤ a → a+2*f.length+1 < 2^(w-1) →
      let consumed:=if f.isEmpty then 0 else 2;
      ∃ t, 1 ≤ t ∧ t ≤ 10 ∧ let d:=run P η c t;
        d.pc=target ∧ ScanHeadWords d side.tag f.head? ∧ d.mem side.ptr=BitVec.ofNat w (a+consumed) ∧
        d.mem (side.ptr+1)=BitVec.ofNat w f.tail.length ∧ WordArray d (a+consumed) (TextScan.words f.tail) ∧
        (∀ i, 16 ≤ i → d.mem i=(if inSpan a consumed i then 0 else c.mem i)) ∧
        (∀ i, i < 16 → i∉({side.ptr,side.ptr+1,side.tag,side.tag+1,10}:Finset ℕ) → d.mem i=c.mem i) ∧
        ∀ j ≤ t, let z:=run P η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          ∀ i, 16 ≤ i → z.mem i=c.mem i ∨ (inSpan a consumed i ∧ z.mem i=0)) ∧
  (∀ (P : Program) (entry target : ℕ), (∀ i < 7, P[entry+i]?=(emitScanFront target)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (a : ℕ) (f : Option TextScan),
      c.pc=entry → c.mem 1=1 → c.mem 15=BitVec.ofNat w a → ScanHeadWords c 8 f →
      16 ≤ a → a+3 < 2^(w-1) →
      let ws:=TextScan.words f.toList;
      ∃ t, 1 ≤ t ∧ t ≤ 7 ∧ let d:=run P η c t;
        d.pc=target ∧ d.mem 15=BitVec.ofNat w (a+ws.length) ∧ WordArray d a ws ∧
        (∀ i, 16 ≤ i → ¬ inSpan a ws.length i → d.mem i=c.mem i) ∧
        (∀ i, i < 16 → i≠10 → i≠15 → d.mem i=c.mem i) ∧
        ∀ j ≤ t, let z:=run P η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          ∀ i, 16 ≤ i → ¬ inSpan a ws.length i → z.mem i=c.mem i)

/-- Complete merge loop. Every input record is erased as it is dequeued, including
unused left records after the right scan ends. Pointers 11/13/15 select the two
inputs and output, and 12/14 hold the two remaining record counts. -/
def scanMergeArrays (entry done : ℕ) : Program :=
  takeScanFront .left entry (entry+24) ++
  takeScanFront .left (entry+12) (entry+36) ++
  takeScanFront .right (entry+24) (entry+36) ++
  scanMergeCode (entry+36) (entry+74) (entry+81) (entry+88) ++
  emitScanFront (entry+12) ++ emitScanFront (entry+24) ++
  [.sub 10 12 1,.bltz 10 done,.jmp (entry+91)] ++ takeScanFront .left (entry+91) (entry+88)

def scanApart (a n b m : ℕ) : Prop := a+n ≤ b ∨ b+m ≤ a

def SnapshotScanMergeSpec : Prop :=
  ∀ (P : Program) (entry done : ℕ), (∀ i < (scanMergeArrays entry done).length,
      P[entry+i]?=(scanMergeArrays entry done)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (a b o : ℕ) (f g : List TextScan),
    c.pc=entry → c.mem 0=0 → c.mem 1=1 → c.mem 2=BitVec.ofNat w 2 → c.mem 3=BitVec.ofNat w 3 →
    c.mem 11=BitVec.ofNat w a → c.mem 12=BitVec.ofNat w f.length →
    c.mem 13=BitVec.ofNat w b → c.mem 14=BitVec.ofNat w g.length → c.mem 15=BitVec.ofNat w o →
    WordArray c a (TextScan.words f) → WordArray c b (TextScan.words g) → (∀ x∈f++g, ScanCountFits w (some x)) →
    16 ≤ a → 16 ≤ b → 16 ≤ o → a+2*f.length+1 < 2^(w-1) → b+2*g.length+1 < 2^(w-1) →
    o+2*(f.length+g.length)+3 < 2^(w-1) →
    scanApart a (2*f.length) b (2*g.length) → scanApart a (2*f.length) o (2*(f.length+g.length)) →
    scanApart b (2*g.length) o (2*(f.length+g.length)) →
    let out:=TextScan.words (TextScan.merge f g);
    ∃ t, t ≤ 80*(1+f.length+g.length) ∧ let d:=run P η c t;
      d.pc=done ∧ WordArray d o out ∧ d.mem 15=BitVec.ofNat w (o+out.length) ∧
      d.mem 11=BitVec.ofNat w (a+2*f.length) ∧ d.mem 13=BitVec.ofNat w (b+2*g.length) ∧
      d.mem 12=0 ∧ d.mem 14=0 ∧
      (∀ i, inSpan a (2*f.length) i ∨ inSpan b (2*g.length) i → d.mem i=0) ∧
      (∀ i≥16, ¬inSpan a (2*f.length) i → ¬inSpan b (2*g.length) i → ¬inSpan o out.length i → d.mem i=c.mem i) ∧
      ∀ j ≤ t, let z:=run P η c j;
        z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
        usedCells z ≤ usedCells c + (16+2*(f.length+g.length):ℕ)

end DynApproxIdx.Main


