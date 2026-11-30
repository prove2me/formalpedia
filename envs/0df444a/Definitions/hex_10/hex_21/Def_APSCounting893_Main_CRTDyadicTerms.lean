-- Prove2me | Definitions.hex_10.hex_21.Def_APSCounting893_Main_CRTDyadicTerms
-- name    : APSCounting893_Main_CRTDyadicTerms
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:54.558106+00:00
-- url     : https://prove2.me/theorems/1021c15a-8a9c-58de-a922-016cea1917d6
-- title:
--   Dyadic CRT summands with retained preceding values
-- statement:
--   For a short integer family $K$, a polynomial field width $W$, and a computation query containing $(x,B,H,p)$, define the dyadic CRT summand
--   $$
--   T=\left\lfloor\frac{a h\,2^H}{p}\right\rfloor,
--   $$
--   where $a$ and $h$ are the first and last fields of the packed value returned by $K$ on $(x,B,p)$. A zero packed value gives the zero summand. A separate carry context places an arbitrary preceding value $K(x)$ at index zero and zero at every other index.
--
--   The data and precision use binary encodings. The definition keeps the actual integer quotient, including all high bits, so that summation can implement the dyadic approximation in the CRT comparison argument.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, proof of Lemma 4.3, p. 10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. Dyadic truncation of the displayed sum of x_i h_i/m_i.

import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

/-- The input is a framed summation context followed by the numerical index. -/
def crtDyadicContext (z : Word) : Word := Turing.MultiTapeTM.unframe z
def crtDyadicIndex (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame z)
def crtDyadicPayload (z : Word) : Word := (crtDyadicContext z).tail
/-- Compute contexts contain the data word, basis bound, and dyadic precision. -/
def crtDyadicX (z : Word) : Word := Turing.MultiTapeTM.unframe (crtDyadicPayload z)
def crtDyadicB (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame (crtDyadicPayload z)))
def crtDyadicH (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame (crtDyadicPayload z)))
def crtDyadicDataWord (z : Word) : Word :=
  false::pairWord (crtDyadicX z) (pairWord (crtDyadicB z).bits (crtDyadicIndex z).bits)
def crtDyadicSource (z : Word) : Word :=
  if (crtDyadicContext z).headD false then crtDyadicPayload z else crtDyadicDataWord z
def crtDyadicWidth (u v : ℕ) (z : Word) : ℕ := polyBound u v (crtDyadicDataWord z).length

def crtDyadicTerm (K : Word → ℕ) (u v : ℕ) (z : Word) : ℕ :=
  let k := K (crtDyadicSource z)
  if (crtDyadicContext z).headD false then if crtDyadicIndex z=0 then k else 0
  else if k=0 then 0
  else (crtPackA (crtDyadicWidth u v z) k*crtPackH (crtDyadicWidth u v z) k)*
    2^crtDyadicH z/crtDyadicIndex z


end APSCounting893.Main


