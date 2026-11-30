-- Prove2me | Definitions.hex_72.hex_c8.Def_APSCounting893_Main_CRTExtensionCandidates
-- name    : APSCounting893_Main_CRTExtensionCandidates
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:38:48.489219+00:00
-- url     : https://prove2.me/theorems/72c89299-4716-58fe-8c81-5ed1bb861194
-- title:
--   Canonical CRT candidates for extending a basis
-- statement:
--   Let $M_B$ be the product of the odd primes at most $B$, and let $q$ be a fresh prime. For a nonnegative integer $X$ and trial residue $i$, the candidate $X_i$ is the canonical Chinese remainder representative satisfying
--   $$
--   0\le X_i<M_Bq,\qquad X_i\equiv X\pmod {M_B},\qquad X_i\equiv i\pmod q.
--   $$
--   The definition uses the actual natural-number CRT representative. When $q=0$ it returns $X$, representing no extension; other failed coprimality cases default to zero.
--
--   This fixes the candidates used by the comparison-based base-extension search. Their original-modulus and new-modulus congruences, size bound, and unique successful trial are subsequent proof obligations.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.4 and proof, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf: candidates X_0,...,X_(p-1) in the extended CRT base.

import Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false
namespace APSCounting893.Main

def crtExtensionCandidate (B q X i : ℕ) : ℕ :=
  if q=0 then X else
    if h : Nat.Coprime (crtOddPrimeProduct B) q then
      (Nat.chineseRemainder h X i).val else 0

end APSCounting893.Main


