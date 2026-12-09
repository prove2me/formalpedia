-- Prove2me | Definitions.hex_fe.hex_34.Def_DynBrooks_RawBankPageMinimum
-- name    : DynBrooks_RawBankPageMinimum
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:25:57.598236+00:00
-- url     : https://prove2.me/theorems/fe34073d-19d2-55f9-8182-5b12c0a9d50c
-- title:
--   Raw word-RAM repair of a per-bank page minimum
-- statement:
--   A finite 17-instruction branch-free routine recalculates the raw local minimum of a bank from its two current page payloads. Register 6 supplies the full-width key and register 8 the bank displacement. The physical result, its exact stored word, preserved cells and execution prefixes are specified, including after a payload update before subtree repair.
-- source:
--   Original raw local minimum maintenance step in the packed sparse-bank write algorithm. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage

namespace DynBrooks

/-- Refresh the chosen bank's raw local minimum from its two current payloads.
The input key and fixed lane are in 6 and 8. Dividing a word by itself gives
its nonzero flag. Every word operation accommodates the largest unsigned key. -/
def bankPageMinimumBlock : Program :=
  [.one 0,.bor 2 6 0,.load 4 2,.add 4 4 8,.load 12 4,.add 4 4 0,.add 4 4 0,
   .load 14 4,.udiv 12 12 12,.udiv 14 14 14,.bor 14 14 12,.sub 12 2 12,
   .sub 14 14 0,.bor 12 12 14,.add 4 4 0,.add 4 4 0,.store 4 12]

/-- On a represented pair of payloads, refresh exactly its local-minimum word.
This operation also applies to a transient arena between a payload write and a
subtree repair. Its final address and value are available in 4 and 12. -/
def RawBankPageMinimumSpec : Prop :=
  ∀ (P : Program) (entry : ℕ), PackedCodeAt P entry bankPageMinimumBlock →
  ∀ (w base banks bank : ℕ) (ω : ℕ → BitVec w) (s : Config w)
    (cells : (ℕ × ℕ) →₀ BitVec w), 0<w → 16≤base → bank<banks → s.pc=entry →
  (s.mem 8).toNat=payloadLane base bank → BankPayloadView base banks s cells →
  let bucket := directorySlot (s.mem 6).toNat
  let addr := (s.mem bucket).toNat+payloadLane base bank+4
  addr<2^w →
  let d := run P ω s 17
  d.mem addr=BitVec.ofNat w (bankPageMinimum cells bank bucket) ∧
  (d.mem 4).toNat=addr ∧ d.mem 12=d.mem addr ∧
  (∀ a, a≠0 → a≠2 → a≠4 → a≠12 → a≠14 → a≠addr → d.mem a=s.mem a) ∧
  (∀ u<17, (∀ a, a≠0 → a≠2 → a≠4 → a≠12 → a≠14 →
    (run P ω s u).mem a=s.mem a) ∧ ¬ IsCompleted P (run P ω s u)) ∧
  ∀ u≤17, let y := run P ω s u
    y.pc=entry+u ∧ y.input=s.input ∧ y.output=s.output ∧ y.coinPos=s.coinPos ∧
    DynApproxIdx.Main.usedCells y ≤ DynApproxIdx.Main.usedCells s+6

end DynBrooks


