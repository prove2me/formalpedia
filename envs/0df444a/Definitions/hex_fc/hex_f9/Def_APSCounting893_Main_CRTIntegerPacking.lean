-- Prove2me | Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
-- name    : APSCounting893_Main_CRTIntegerPacking
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:15.246273+00:00
-- url     : https://prove2.me/theorems/fcf9b60d-d724-5e0d-b8ac-501f51934ba2
-- title:
--   Three-field integer encoding for CRT inverse certificates
-- statement:
--   For a natural width $W$, put $U=2^W$. Encode residue data $a,c,h$ by
--   $$
--   v=a+U(c+Uh).
--   $$
--   The decoded fields are
--   $$
--   a=v\bmod U,\qquad
--   c=\lfloor v/U\rfloor\bmod U,\qquad
--   h=\lfloor v/U^2\rfloor.
--   $$
--   The final field retains all higher digits, so the fields reconstruct the entire input integer. For certificates, the three values are the original residue, the cofactor residue, and its bounded modular inverse. This arithmetic encoding supports a single bounded search for their joint value.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, Lemma 4.3 and its cofactor inverses, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. The integer encoding is an auxiliary uniform implementation of that residue data for Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
set_option autoImplicit false
namespace APSCounting893.Main
def crtPack (W a c h : ℕ) : ℕ := a+2^W*(c+2^W*h)
def crtPackA (W v : ℕ) : ℕ := v%2^W
def crtPackC (W v : ℕ) : ℕ := (v/2^W)%2^W
def crtPackH (W v : ℕ) : ℕ := v/(2^W*2^W)
end APSCounting893.Main


