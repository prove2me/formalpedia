-- Prove2me | Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
-- name    : APSCounting893_Main_FiniteFieldReductionCircuit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T18:06:48.848248+00:00
-- url     : https://prove2.me/theorems/b0688d9a-9a77-5921-b634-a1c6bd7b532a
-- title:
--   Prime-field coefficient presentations and weighted finite-field reduction circuits
-- statement:
--   For a prime p, the prime-field coefficient presentation is the supported quotient presentation $\mathbb F_p[T]/(T)$. For a polynomial $f\in\mathbb F_p[T]$, its coordinate list records the canonical residues of its coefficients from degree zero through its degree as denominator-one rational encodings.
--
--   Given an n-input circuit C and defining polynomial f, let B be the shared coefficient-lift circuit and let N be the number of gates of B. The finite-field reduction circuit is the explicit weighted parameter circuit with parameter coordinate n plus one and exponent
--   $$
--   E=(\deg f)\,2^N.
--   $$
--   Its intended outputs are the lifted original outputs, the defining-polynomial value, and that value multiplied by the E-th power of each input coordinate.
--
--   These are concrete circuit constructors and coefficient encodings. Their semantic APS equivalence and uniform complexity bounds are separate theorem targets; the constructors introduce no degree or characteristic promise.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, input circuit and formal-degree discussion, printed p. 15; Remark 6.7, printed p. 27, finite coefficient fields and residue specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, finite-extension root-parameter representation, printed p. 50 (PDF page 52). https://arxiv.org/pdf/2602.17904. These are derived implementation definitions for the explicitly proved weighted coefficient-lifting equivalence, using the standard circuit degree bound 2^N.

import Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
/-- The prime field as a supported one-generator quotient presentation. -/
noncomputable def primeCoefficientPresentation (p : ℕ) (hp : p.Prime) : CoefficientPresentation := by
  letI : Fact p.Prime := ⟨hp⟩
  exact .finite p hp (Polynomial.X : Polynomial (ZMod p)) Polynomial.irreducible_X
/-- Canonical finite-field coefficients, represented by denominator-one rational encodings. -/
def finitePolynomialCoordinateList {p : ℕ} (f : Polynomial (ZMod p)) : List ℚ :=
  (List.range (f.natDegree+1)).map (fun i => ((f.coeff i).val : ℚ))
@[simp] lemma finite_polynomial_coordinate_list_length {p : ℕ} (f : Polynomial (ZMod p)) :
    (finitePolynomialCoordinateList f).length=f.natDegree+1 := by
  simp only [finitePolynomialCoordinateList,List.length_map,List.length_range]
/-- Eliminate the extension generator by a shared parameter and explicit pole-control outputs. -/
def finiteFieldAPSReductionCircuit {p n : ℕ} (f : Polynomial (ZMod p)) (C : ArithmeticCircuit n) :
    ArithmeticCircuit (n+1) :=
  let B := coefficientLiftCircuit C
  weightedParameterCircuit B (finitePolynomialCoordinateList f) (Fin.last n)
    (f.natDegree*2^B.gates.length)
@[simp] lemma prime_coefficient_presentation_degree (p : ℕ) (hp : p.Prime) :
    (primeCoefficientPresentation p hp).degree=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  simp only [primeCoefficientPresentation,CoefficientPresentation.degree,Polynomial.natDegree_X]
end APSCounting893.Main


