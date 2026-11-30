-- Prove2me | Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
-- name    : APSCounting893_Main_KroneckerPackingData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:11:23.764743+00:00
-- url     : https://prove2.me/theorems/9eec702b-c033-5d75-a477-5b2c74441a0a
-- title:
--   Integral circuit semantics and signed Kronecker packing
-- statement:
--   This interface records integral numerator–denominator evaluation of division-free arithmetic circuits and the signed Kronecker packing used for implicit coefficient access. A raw gate list is evaluated over $\mathbb Z[X_1,\ldots,X_L]$ by clearing denominators gate by gate. Missing wires cause failure; a failed output defaults to $(0,1)$. Unused or out-of-range variable labels are interpreted as zero, and unsupported operation tags as multiplication.
--
--   For an input word, decode its circuit and output wire. If the decoded gate list has $s$ gates and encoded length $l$, set
--   $$K=2^s+1,\qquad b=(l+1)2^s+2,\qquad N=K^L.$$
--   For the integral output numerator $P$, substitute $X_i=Z^{K^i}$ to obtain $p(Z)$ and define
--   $$X=\max\left(0,\ p(2^b)+2^{b-1}\sum_{i=0}^{N-1}(2^b)^i\right).$$
--   These are semantic definitions; computing expanded polynomials or the packed integer is unnecessary. On valid circuit encodings they support the source's coefficient-bit reduction. The conventions on malformed words make the intermediate language total.
-- source:
--   Derived explicit implementation of Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, gatewise denominator clearing and Kronecker reduction to BitSLP; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Radix and offset constants are explicit safe bounds for this reduction.

import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_34.hex_f1.Def_APSCounting893_Main_ModularJacobianData
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

noncomputable def rawPolynomialGateValue (L : ℕ) (prior : List (IntegerPolynomialPair L))
    (g : RawGate) : Option (IntegerPolynomialPair L) :=
  if g.1=0 then
    some (if h : g.2.1<L then (MvPolynomial.X ⟨g.2.1,h⟩,1) else (0,1))
  else if g.1=1 then some (MvPolynomial.C (signedNatValue (g.2.2.2,g.2.1)),MvPolynomial.C (g.2.2.1 : ℤ))
  else do
    let a←prior[g.2.1]?
    let b←prior[g.2.2.1]?
    return if g.1=2 then a.add b else if g.1=3 then a.sub b else a.mul b

noncomputable def rawPolynomialCircuitValues (L : ℕ) (gates : List RawGate) :
    Option (List (IntegerPolynomialPair L)) :=
  gates.foldl (fun acc g=>do
    let prior←acc
    let value←rawPolynomialGateValue L prior g
    return prior++[value]) (some [])

def sanitizedRawGate (g : RawGate) : RawGate := if g.1≤3 then g else (4,g.2)

noncomputable def rawPolynomialCircuitOutput (L : ℕ) (gates : List RawGate) (wire : ℕ) :
    IntegerPolynomialPair L := (((rawPolynomialCircuitValues L gates).getD [])[wire]?).getD (0,1)

noncomputable def kroneckerPolynomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.X^(B^i.val)) p

noncomputable def shiftedPolynomialValue (p : Polynomial ℤ) (B H N : ℕ) : ℤ :=
  p.eval (B : ℤ)+(H : ℤ)*∑ i ∈ Finset.range N,(B : ℤ)^i

def decodedPolynomialSource (x : Word) : RawCircuit × Word :=
  (decodeRawCircuit x).getD ((0,([],[])),[])

def decodedPolynomialGates (x : Word) : List RawGate := (decodedPolynomialSource x).1.2.1

def decodedPolynomialWire (x : Word) : ℕ := ofBits (decodedPolynomialSource x).2

def rawCoefficientEncodingSize (gates : List RawGate) : ℕ := (encList encRawGate gates).length

def kroneckerPackingRadix (x : Word) : ℕ := 2^(decodedPolynomialGates x).length+1

def kroneckerPackingWidth (x : Word) : ℕ :=
  (rawCoefficientEncodingSize (decodedPolynomialGates x)+1)*2^(decodedPolynomialGates x).length+2

def kroneckerPackingCount (x : Word) : ℕ := kroneckerPackingRadix x^x.length

noncomputable def decodedPackedPolynomial (x : Word) : Polynomial ℤ :=
  kroneckerPolynomial (kroneckerPackingRadix x)
    (rawPolynomialCircuitOutput x.length (decodedPolynomialGates x) (decodedPolynomialWire x)).1

noncomputable def decodedPackedInteger (x : Word) : ℕ :=
  (shiftedPolynomialValue (decodedPackedPolynomial x) (2^kroneckerPackingWidth x)
    (2^(kroneckerPackingWidth x-1)) (kroneckerPackingCount x)).toNat

end APSCounting893.Main


