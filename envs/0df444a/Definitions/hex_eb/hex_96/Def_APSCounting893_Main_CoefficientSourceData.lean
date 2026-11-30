-- Prove2me | Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
-- name    : APSCounting893_Main_CoefficientSourceData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:56.108755+00:00
-- url     : https://prove2.me/theorems/eb9695f9-f2c1-58bd-a04e-09ef399c6be6
-- title:
--   One total source for packed numerators, cleared denominators and offsets
-- statement:
--   This interface combines the integer data used by the source's coefficient-access reduction. For a decoded circuit word $x$, write $X(x)$ for its signed Kronecker packed output numerator, $D(x)$ for its cleared constant denominator, and $b(x)$ for the packing block width. The total tagged family $T$ is
--   $$T(0x)=X(x),\qquad T(10x)=D(x),\qquad T(11x)=2^{b(x)-1}.$$
--   The denominator is extracted from the constant coefficient of the integral output denominator. Its interpretation as a nonnegative constant polynomial is proved separately. Missing tag bits have value zero, giving the same total-word convention as the circuit decoder.
--
--   One common bit oracle for this family supplies all three operands needed to recover a rational coefficient from a packed radix digit. No polynomial coefficient table is expanded.
-- source:
--   Derived common-oracle interface for Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, gatewise rational denominator clearing and Kronecker reduction to BitSLP in CH; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

noncomputable def rawOutputDenominator (L : ℕ) (gates : List RawGate) (wire : ℕ) : ℕ :=
  ((rawPolynomialCircuitOutput L gates wire).2.coeff 0).toNat

noncomputable def decodedIntegerDenominator (x : Word) : ℕ :=
  rawOutputDenominator x.length (decodedPolynomialGates x) (decodedPolynomialWire x)

noncomputable def coefficientSourceValue (w : Word) : ℕ :=
  if w.headD false then
    if w.tail.headD false then 2^(kroneckerPackingWidth w.tail.tail-1)
    else decodedIntegerDenominator w.tail.tail
  else decodedPackedInteger w.tail

end APSCounting893.Main


