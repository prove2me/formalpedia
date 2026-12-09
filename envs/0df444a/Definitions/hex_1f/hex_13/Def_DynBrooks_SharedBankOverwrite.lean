-- Prove2me | Definitions.hex_1f.hex_13.Def_DynBrooks_SharedBankOverwrite
-- name    : DynBrooks_SharedBankOverwrite
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:07:44.180375+00:00
-- url     : https://prove2.me/theorems/1f13262e-a32f-5753-9f3b-caed735f0b53
-- title:
--   Physical occupied-cell replacement in the full shared-bank memory representation
-- statement:
--   An existing nonzero sparse-bank cell is overwritten by another nonzero word. The eight-instruction finite word-RAM payload block has prepared key and value registers and a constant lane displacement. Its new memory must satisfy the entire shared sparse-bank invariant, using exactly the previous compact page order and all previous per-bank tournament caches. The register, address, external-stream and prefix resource effects are specified.
-- source:
--   Original occupied-to-occupied branch of the packed sparse-bank write algorithm. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_4b.hex_30.Def_DynBrooks_SharedBankStorage
import Definitions.hex_bc.hex_82.Def_DynBrooks_PackedPut

namespace DynBrooks

/-- Writing a nonzero word over an existing nonzero word preserves the entire
concrete bank representation, including all page order, counts, local keys and
subtree caches. Only one arena field and the three fetch temporaries change. -/
def SharedBankOverwriteSpec : Prop :=
  ∀ (P : Program) (entry R B b : ℕ), b<B →
  (∀ i<8, P[entry+i]?=bankPayloadPutBlock[i]?) →
  ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : BankConfig w) (s : Config w)
    (store : SharedBankStorage R B w c.cells s.mem),
  let k := (s.mem 6).toNat
  let v := s.mem 10
  let base := sharedBankBase R B
  0<w → s.pc=entry → (s.mem 8).toNat=payloadLane base b → c.cells (b,k)≠0 → v≠0 →
  let d := run P ω s 8
  let a := payloadAddress s.mem base b k
  d.pc=entry+8 ∧ d.mem a=v ∧
  (∃ h : SharedBankStorage R B w (c.cells.update (b,k) v) d.mem,
    h.pages=store.pages ∧ h.cache=store.cache) ∧
  (∀ x, x≠0 → x≠2 → x≠4 → x≠a → d.mem x=s.mem x) ∧
  ∀ i≤8, let z := run P ω s i
    z.pc=entry+i ∧ z.input=s.input ∧ z.output=s.output ∧ z.coinPos=s.coinPos ∧
    DynApproxIdx.Main.usedCells z ≤ DynApproxIdx.Main.usedCells s+4

end DynBrooks


