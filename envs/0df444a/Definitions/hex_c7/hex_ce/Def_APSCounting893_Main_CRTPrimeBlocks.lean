-- Prove2me | Definitions.hex_c7.hex_ce.Def_APSCounting893_Main_CRTPrimeBlocks
-- name    : APSCounting893_Main_CRTPrimeBlocks
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:06.344137+00:00
-- url     : https://prove2.me/theorems/c7ce3bc3-f3c6-5b96-a2a0-67e0d59f3677
-- title:
--   Consecutive odd-prime CRT blocks and a fresh-prime extension
-- statement:
--   For natural bounds $A,B$, define the consecutive odd-prime block and its actual product by
--   $$
--   S_{(A,B]}=S_B\setminus S_A,
--   \qquad M_{(A,B]}=\prod_{p\in S_{(A,B]}}p.
--   $$
--   Here $S_T$ denotes the odd primes at most $T$. The block cofactor at a modulus $p$ is the same finite product with $p$ omitted. An extended block optionally inserts one fresh prime $q$; the zero tag means no insertion. The validity predicate requires a nonzero extra modulus to be prime and absent from the old block.
--
--   These actual finite sets and products describe the prime blocks in CRT division and their basis extensions. They include empty blocks and an extra prime two.
-- source:
--   Hesse–Allender–Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, Section 4, Lemma 4.5 and Theorem 4.1, p. 11, https://www.cs.rutgers.edu/~allender/papers/division.pdf; implicit arithmetic for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
set_option autoImplicit false
namespace APSCounting893.Main

def crtPrimeBlockModuli (A B : ℕ) : Finset ℕ := crtOddPrimeModuli B \ crtOddPrimeModuli A
def crtPrimeBlockProduct (A B : ℕ) : ℕ := ∏ p ∈ crtPrimeBlockModuli A B,p
def crtPrimeBlockCofactor (A B p : ℕ) : ℕ := ∏ r ∈ (crtPrimeBlockModuli A B).erase p,r
def crtPrimeBlockExtendedModuli (A B q : ℕ) : Finset ℕ :=
  if q=0 then crtPrimeBlockModuli A B else insert q (crtPrimeBlockModuli A B)
def crtPrimeBlockExtendedProduct (A B q : ℕ) : ℕ := ∏ p ∈ crtPrimeBlockExtendedModuli A B q,p
def crtPrimeBlockExtendedCofactor (A B q p : ℕ) : ℕ := ∏ r ∈ (crtPrimeBlockExtendedModuli A B q).erase p,r
def ValidCRTPrimeBlockExtra (A B q : ℕ) : Prop :=
  q=0 ∨ q.Prime ∧ q ∉ crtPrimeBlockModuli A B

end APSCounting893.Main


