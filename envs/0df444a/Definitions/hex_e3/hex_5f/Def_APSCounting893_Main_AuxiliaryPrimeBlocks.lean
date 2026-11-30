-- Prove2me | Definitions.hex_e3.hex_5f.Def_APSCounting893_Main_AuxiliaryPrimeBlocks
-- name    : APSCounting893_Main_AuxiliaryPrimeBlocks
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:12:53.381232+00:00
-- url     : https://prove2.me/theorems/e35f8578-6384-58ef-80a3-7e4eb5d65aa0
-- title:
--   Disjoint rank blocks of primes for auxiliary CRT moduli
-- statement:
--   Let $P(r)$ denote the prime selected at positive rank $r$. Given an offset $o$, width $w$, and block index $i$, define the actual finite product
--   $$
--   A_i=\prod_{0\le j<w}P(o+iw+j+1).
--   $$
--   The consecutive rank intervals are disjoint for different block indices. These products are the auxiliary moduli used to compare division by a power of two with division by a product of odd primes. Width zero gives the empty product one.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf: disjoint blocks of consecutive short odd primes form large pairwise coprime auxiliary moduli. The bit-length-based block size and explicit polynomial prime bound here are sufficient variants for the same CRT construction used in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
set_option autoImplicit false
namespace APSCounting893.Main
def auxiliaryPrimeBlock (P : ℕ → ℕ) (offset width i : ℕ) : ℕ :=
  ∏ j : Fin width,P (offset+i*width+j.val+1)
end APSCounting893.Main


