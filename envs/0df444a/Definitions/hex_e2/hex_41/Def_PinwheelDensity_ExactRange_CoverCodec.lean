-- Prove2me | Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
-- name    : PinwheelDensity_ExactRange_CoverCodec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:04:01.861929+00:00
-- url     : https://prove2.me/theorems/e241d764-cc10-5b5d-9f63-7876fb72c678
-- title:
--   Short constructors for coverage certificates
-- statement:
--   Short constructor functions for the certificate data of the domain-covering checker. They abbreviate a bound $\langle a,b,\mathrm{strict}\rangle$ (`qF a b` is the weak bound $a/b$, `qT a b` the strict bound), split nodes of coverage trees (`sF`/`sT` for a split at coordinate $i$ with value $a/b$, the left branch taking the weak or strict side), box leaves (`bx`), and the nodes of the word tree (`lf`, `nd`).
--
--   These are plain abbreviations: each unfolds by one $\beta$-reduction to the corresponding constructor. They keep the large certificate files short.
-- source:
--   Arisan (paper 387), Appendix C (split trees, cyclic word certificates)

import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck

namespace PinwheelDensity.ExactRange.Cover

def qF (a b : ℕ) : QB := ⟨a, b, false⟩

def qT (a b : ℕ) : QB := ⟨a, b, true⟩

def sF (i a b : ℕ) (l r : CTree) : CTree := CTree.split i a b false l r

def sT (i a b : ℕ) (l r : CTree) : CTree := CTree.split i a b true l r

def bx (k : ℕ) : CTree := CTree.box k

def lf (w : List ℕ) (b : List QB) : BT := BT.leaf w b

def nd (l r : BT) : BT := BT.node l r

end PinwheelDensity.ExactRange.Cover


