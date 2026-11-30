-- Prove2me | Definitions.hex_36.hex_7c.Def_APSCounting893_Main_OddPrimeCount
-- name    : APSCounting893_Main_OddPrimeCount
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:55:07.471326+00:00
-- url     : https://prove2.me/theorems/367c9694-81c5-5588-889a-2188b3b5db9a
-- title:
--   Number of odd primes below a binary bound
-- statement:
--   For a natural bound $B$, define
--   $$
--   \pi_{\mathrm{odd}}(B)=\#\{p\in\mathbb N: p\text{ is prime},\ p\ne2,\ p\le B\}.
--   $$
--   This finite count indexes the odd primes used as CRT moduli. The bounds zero, one, and two all give zero. The definition uses actual primality and does not assume a primality oracle.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Theorem 4.1 proof, pp. 10–11, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The proof constructs the list of short primes for CRT conversion; bounded counting and the shared-oracle carry encoding formalized here support Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_d3.hex_cf.Def_APSCounting893_Main_TaggedPrimeFactors
set_option autoImplicit false
namespace APSCounting893.Main
def oddPrimeCount (B : ℕ) : ℕ := ((Finset.range (B+1)).filter
  (fun p => p.Prime ∧ p≠2)).card
end APSCounting893.Main


