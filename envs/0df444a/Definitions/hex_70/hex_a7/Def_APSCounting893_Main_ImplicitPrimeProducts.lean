-- Prove2me | Definitions.hex_70.hex_a7.Def_APSCounting893_Main_ImplicitPrimeProducts
-- name    : APSCounting893_Main_ImplicitPrimeProducts
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:24.664845+00:00
-- url     : https://prove2.me/theorems/70a742c3-b06b-53fd-b4ef-19b32981aff1
-- title:
--   Prime residues of implicit iterated products
-- statement:
--   Let $F$ be a family of natural numbers indexed by binary words. A framed input $b$ contains an original word $x$ and a binary modulus $p$. For fixed natural constants $a,b_0$, put $r=a(|x|+1)^{b_0}$ and define
--   $$
--   \operatorname{ProdRes}_F(b)=\left(\prod_{i<2^r}F(\operatorname{frame}(x)\,\operatorname{lowbits}_r(i))\right)\bmod p.
--   $$
--   The index word has exactly $r$ bits, so the product runs over every binary word of that length. This is an actual finite product of the specified integers. The intended queries have prime modulus; the definition is total on other words as well. This value is the CRT coordinate of an implicitly indexed iterated product.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Step 2 and Lemma 4.1, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The relativized implicit arithmetic is used in Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
def implicitPrimeProductValue (F : Word → ℕ) (a b : ℕ) (base : Word) : ℕ :=
  (∏ i : Fin (2^polyBound a b (Turing.MultiTapeTM.unframe base).length),
    F (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe base)++
      lowBits (polyBound a b (Turing.MultiTapeTM.unframe base).length) i.val))%
        ofBits (Turing.MultiTapeTM.dropFrame base)
end APSCounting893.Main


