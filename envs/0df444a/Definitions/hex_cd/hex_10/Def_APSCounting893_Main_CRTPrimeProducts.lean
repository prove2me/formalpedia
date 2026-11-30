-- Prove2me | Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
-- name    : APSCounting893_Main_CRTPrimeProducts
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:28:21.14887+00:00
-- url     : https://prove2.me/theorems/cd10af16-d61b-46cf-b179-76210bd64456
-- title:
--   Actual odd-prime CRT bases and their cofactors
-- statement:
--   For a natural bound $B$, let $S_B$ be the finite set of odd primes at most $B$. Define the actual integer products
--   $$
--   M_B=\prod_{p\in S_B}p,
--   \qquad C_{B,e}=\prod_{p\in S_B\setminus\{e\}}p.
--   $$
--   Empty products are one. An explicit polynomial grid bound is
--   $$
--   Q(H)=4\bigl(8((H+10)^4+1)((H+10)^4+2)+1\bigr).
--   $$
--   The verified prime-supply theorem gives enough moduli below this grid to make the CRT product at least $2^H$. The cofactors supply the modular inverses used in CRT reconstruction and comparison. These definitions contain actual finite sets and products, with no assumed residue or comparison oracle.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Chinese remainder bases, cofactors, and Lemmas 4.3–4.4, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The explicit polynomial grid uses the verified auxiliary prime-supply bound for the same construction in Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_d3.hex_cf.Def_APSCounting893_Main_TaggedPrimeFactors
set_option autoImplicit false
namespace APSCounting893.Main

def crtOddPrimeModuli (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter (fun p => p.Prime ∧ p≠2)

def crtOddPrimeProduct (B : ℕ) : ℕ := ∏ p ∈ crtOddPrimeModuli B,p

def crtOddPrimeCofactor (B e : ℕ) : ℕ := ∏ p ∈ (crtOddPrimeModuli B).erase e,p

def crtPrimeGrid (H : ℕ) : ℕ :=
  4*(((H+10)^4+1)*(8*((H+10)^4+2))+1)

end APSCounting893.Main


