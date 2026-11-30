-- Prove2me | Definitions.hex_ae.hex_18.Def_APSCounting893_Main_IndexedResidueArithmetic
-- name    : APSCounting893_Main_IndexedResidueArithmetic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T06:43:05.772196+00:00
-- url     : https://prove2.me/theorems/ae18415c-304c-52c7-b4fb-a04b6ba6da56
-- title:
--   Indexed residues of an implicit binary integer family
-- statement:
--   Let $F$ be a family of natural numbers indexed by finite binary words. For a word encoding an original input $x$, a binary modulus $p$, and a factor index $i$, define
--   $$
--   \operatorname{Res}_F(x,p,i)=F(\operatorname{frame}(x)\,i)\bmod\max(2,p).
--   $$
--   The source word and modulus are recovered by the fixed frame decoder, making this a total function even on malformed words. The convention $\max(2,p)$ includes moduli zero and one without division by zero. For every prime modulus, it is the ordinary residue. This interface allows implicit integers to be converted from binary bit access to prime-residue access.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The implicit, relativized version supports Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def indexedResidueSource (z : Word) : Word :=
  Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe z))++
    Turing.MultiTapeTM.dropFrame z

def indexedResiduePrime (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe z))

def indexedResidue (F : Word → ℕ) (z : Word) : ℕ :=
  F (indexedResidueSource z)%max 2 (indexedResiduePrime z)
end APSCounting893.Main


