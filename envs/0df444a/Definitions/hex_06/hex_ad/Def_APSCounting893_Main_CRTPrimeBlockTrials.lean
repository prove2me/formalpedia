-- Prove2me | Definitions.hex_06.hex_ad.Def_APSCounting893_Main_CRTPrimeBlockTrials
-- name    : APSCounting893_Main_CRTPrimeBlockTrials
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:58.851297+00:00
-- url     : https://prove2.me/theorems/06ad03f5-517c-5d84-affb-33f3643b63d3
-- title:
--   Canonical CRT trial representatives for a prime block
-- statement:
--   For an odd-prime block with product $M$, a fresh prime $q$, and natural residues $X,i$, define $X_i$ to be the canonical Chinese remainder representative satisfying
--   $$
--   X_i\equiv X\pmod M,\qquad X_i\equiv i\pmod q,\qquad 0\le X_i<Mq.
--   $$
--   The definition uses the actual natural-number Chinese remainder construction when $M$ and $q$ are coprime. The zero extension tag returns $X$, and a noncoprime nonzero tag returns zero.
--
--   These trial integers are the objects compared against the old modulus in CRT base extension. The definition makes no assumption about which trial succeeds.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.4 and its proof, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf; prime blocks from Theorem 4.1, p. 11, for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
import Mathlib.Data.Nat.ChineseRemainder
set_option autoImplicit false
namespace APSCounting893.Main

def crtPrimeBlockTrial (A B q X i : ℕ) : ℕ :=
  if q=0 then X
  else if hc : Nat.Coprime (crtPrimeBlockProduct A B) q then (Nat.chineseRemainder hc X i).val else 0

end APSCounting893.Main


