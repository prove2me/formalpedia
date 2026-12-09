-- Prove2me | Definitions.hex_61.hex_b4.Def_DynBrooks_RawBankPageScan
-- name    : DynBrooks_RawBankPageScan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:50:48.479646+00:00
-- url     : https://prove2.me/theorems/61b44411-41a4-522e-8ad6-4e6cfb3b903c
-- title:
--   Physical finite full-page occupancy scan over every sparse bank
-- statement:
--   Scan both payload words of each statically named bank in one physical directory page and detect a remaining occupant. No physical directory or payload word changes. The register, address and prefix bounds are uniform over all full-width words, including real keys equal to the empty local-minimum sentinel.
-- source:
--   Original raw page-retirement test for the compact sparse-bank compiler. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_1a.hex_5e.Def_DynBrooks_SharedBankWritePlan

namespace DynBrooks

/-- Consume the two current payload lanes, then advance eight physical words to
the next statically named bank. `12` is the accumulated bitwise union. -/
def bankPageScanPair : Program := [.load 2 4,.bor 12 12 2,.add 4 4 14,.load 2 4,.bor 12 12 2,.add 4 4 16]

def bankPageScanRows : ℕ → Program
  | 0 => []
  | n+1 => bankPageScanRows n ++ bankPageScanPair

def bankPageScanSetup : Program :=
  [.one 0,.bor 2 6 0,.load 4 2,.add 4 4 8,.sub 12 0 0,.add 14 0 0,.add 16 14 14,.add 16 16 14]

def bankPageScanBlock (banks : ℕ) : Program := bankPageScanSetup ++ bankPageScanRows banks

/-- Scanning both raw payloads of each bank tests occupancy without relying on
the local minimum sentinel. The input area base is in register 8 and an
arbitrary key on the page is in register 6. The result is nonzero exactly for
an occupied page; no directory, payload, count or direct source word is written. -/
def RawBankPageScanSpec : Prop :=
  ∀ (P : Program) (entry B : ℕ), PackedCodeAt P entry (bankPageScanBlock B) →
  ∀ (w base : ℕ) (ω : ℕ → BitVec w) (s : Config w) (cells : (ℕ × ℕ) →₀ BitVec w),
    0<w → 16≤base → s.pc=entry → (s.mem 8).toNat=2*base → BankPayloadView base B s cells →
    let bucket := directorySlot (s.mem 6).toNat
    let addr := (s.mem bucket).toNat+2*base
    addr+8*B<2^w →
    let t := 8+6*B
    let d := run P ω s t
    (d.mem 12≠0 ↔ bankPageOccupied B cells bucket=true) ∧ (d.mem 4).toNat=addr+8*B ∧
    (∀ i<t, ¬IsCompleted P (run P ω s i)) ∧
    ∀ i≤t, let y := run P ω s i
      y.pc=entry+i ∧ y.input=s.input ∧ y.output=s.output ∧ y.coinPos=s.coinPos ∧
      (∀ a, a≠0 → a≠2 → a≠4 → a≠12 → a≠14 → a≠16 → y.mem a=s.mem a) ∧
      DynApproxIdx.Main.usedCells y ≤ DynApproxIdx.Main.usedCells s+6

end DynBrooks


