-- Prove2me | Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
-- name    : APSCounting893_Main_PackedCoefficientRepresentations
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T05:40:16.8653+00:00
-- url     : https://prove2.me/theorems/1103d6fc-cb41-527c-9acf-ca8b472605d6
-- title:
--   Signed coefficient representations from packed resultant nodes
-- statement:
--   A rational node stores a signed magnitude and a denominator, without requiring the fraction to be reduced. For a four-variable coefficient query, encode its exponent vector by the radix-$B$ integer $t=\sum_{i=0}^3e_iB^i$. The coefficient representation reads the node for the framed input and this packed index when every $e_i<B$, and returns $(0,1)$ otherwise.
--
--   The sampled-resultant radix is
--   $$B(x)=2^{32(|x|+1)^2}+1.$$
--   It strictly exceeds the degree bound for actual sampled resultant inputs. The zero branch permits representation heights to be bounded independently of arbitrarily long exponent queries. These definitions specify the representation interface; its correctness and complexity are separate proof obligations.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 6.3 and Theorem 6.4, printed pp. 25–26, rational coefficient representations and their uniform height bound; Equation (6.3), printed p. 24, degree bound. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the bounded-box coefficient representation used after Kronecker interpolation.

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Mathlib.Data.Nat.Digits.Defs
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
/-- A signed magnitude and a positive-denominator slot, before reduction of the fraction. -/
noncomputable def packedNodeRationalPair (F : Word → ℕ) (u : Word) : ℤ × ℕ:=
  (if (F (rationalNodeSign u)).testBit 0 then -(F (rationalNodeMagnitude u) : ℤ)
    else (F (rationalNodeMagnitude u) : ℤ),F (rationalNodeDenominator u))
/-- A total four-variable coefficient representation; exponents outside the prescribed box give zero. -/
noncomputable def packedCoefficientRepresentation (F : Word → ℕ) (node : Word → Word)
    (B : Word → ℕ) : CoefficientRepresentation 3:=
  fun x e=>if ∀ i,e i<B x then
    packedNodeRationalPair F (node (frame x++(Nat.ofDigits (B x) (List.ofFn (fun i=>e i))).bits))
    else (0,1)
/-- A uniform radix strictly above the sampled resultant degree bound. -/
def sampledResultantCoefficientRadix (x : Word) : ℕ:=2^polyBound 32 2 x.length+1
end APSCounting893.Main


