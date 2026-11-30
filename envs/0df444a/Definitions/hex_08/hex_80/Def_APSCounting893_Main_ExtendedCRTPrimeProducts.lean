-- Prove2me | Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
-- name    : APSCounting893_Main_ExtendedCRTPrimeProducts
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:59.376127+00:00
-- url     : https://prove2.me/theorems/08807f7e-7193-56e8-a5b0-1a236fa33bd7
-- title:
--   Actual CRT basis extended by one prime
-- statement:
--   Let $S_B$ be the odd primes at most $B$. For a new prime $q\notin S_B$, define
--   $$
--   S'_{B,q}=S_B\cup\{q\},\qquad
--   M'_{B,q}=\prod_{p\in S'_{B,q}}p,\qquad
--   C'_{B,q,p}=\prod_{r\in S'_{B,q}\setminus\{p\}}r.
--   $$
--   The validity predicate requires that $q$ be a prime outside the old basis. It allows the even prime two. A separate $q=0$ convention represents retaining the old basis without extension.
--
--   These are actual finite sets and products, used in CRT base extension and division by basis products. The validity predicate is a semantic promise; membership and product identities are subsequent theorem obligations.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.4, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf: extension from M to M prime. The zero convention encodes the no-extension case.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
set_option autoImplicit false
namespace APSCounting893.Main

def extendedCRTPrimeModuli (B q : ℕ) : Finset ℕ :=
  if q=0 then crtOddPrimeModuli B else insert q (crtOddPrimeModuli B)
def extendedCRTPrimeProduct (B q : ℕ) : ℕ := ∏ p ∈ extendedCRTPrimeModuli B q,p
def extendedCRTPrimeCofactor (B q p : ℕ) : ℕ := ∏ r ∈ (extendedCRTPrimeModuli B q).erase p,r
def ValidExtendedCRTPrime (B q : ℕ) : Prop :=
  q=0 ∨ (q.Prime ∧ q ∉ crtOddPrimeModuli B)

end APSCounting893.Main


