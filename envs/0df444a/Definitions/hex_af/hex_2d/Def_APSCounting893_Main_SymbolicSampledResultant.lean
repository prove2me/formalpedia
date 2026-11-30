-- Prove2me | Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
-- name    : APSCounting893_Main_SymbolicSampledResultant
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T08:58:18.000113+00:00
-- url     : https://prove2.me/theorems/af2d2fa3-1576-5424-b5de-d9ed80d87fa4
-- title:
--   The symbolic auxiliary resultant before sampling
-- statement:
--   For a reduced rational circuit $I$, introduce independent parameter variables $\Theta=(c,\alpha,\lambda)$. This defines the actual normalized homogeneous resultant
--   $$
--   R_\Theta\in\mathbb Q[\Theta,\epsilon,w,t,T].
--   $$
--   The input polynomials, homogenizing degrees and perturbed equations are those of the circuit's existing auxiliary resultant. The coefficient ring initially records the parameter variables; the flattening homomorphism then places them before the four auxiliary variables, in the order $\epsilon,w,t,T$. This is the symbolic polynomial used to analyze random specialization in Section 6.2.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Equation (5.3) and Section 6.2 immediately before Equation (6.2), printed pp. 21, 24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
namespace APSCounting893.Main

/-- Put the parameter variables first and the four auxiliary variables last. -/
noncomputable def parameterAuxiliaryFlatten (s : ℕ) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin s) ℚ) →+*
      MvPolynomial (Fin (s+4)) ℚ :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.rename (fun i : Fin s => i.castAdd 4)).toRingHom
    (fun i : Fin 4 => MvPolynomial.X (i.natAdd s))

/-- Independent indeterminates for the actual projection, line and linear-form coefficients. -/
noncomputable def symbolicSampleCoordinates (I : ReducedCircuit) :
    (Fin I.n → MvPolynomial (Fin (I.n+I.n+(I.n+1))) ℚ) ×
    (Fin I.n → MvPolynomial (Fin (I.n+I.n+(I.n+1))) ℚ) ×
    (Fin (I.n+1) → MvPolynomial (Fin (I.n+I.n+(I.n+1))) ℚ) :=
  (fun i => MvPolynomial.X ((i.castAdd I.n).castAdd (I.n+1)),
   fun i => MvPolynomial.X ((i.natAdd I.n).castAdd (I.n+1)),
   fun i => MvPolynomial.X (i.natAdd (I.n+I.n)))

/-- The normalized homogeneous resultant with independent parameter variables, before sampling. -/
noncomputable def symbolicSampledResultant (I : ReducedCircuit) :
    MvPolynomial (Fin (I.n+I.n+(I.n+1)+4)) ℚ :=
  let s := symbolicSampleCoordinates I
  parameterAuxiliaryFlatten (I.n+I.n+(I.n+1))
    (auxiliaryResultant
      (fun j => MvPolynomial.map MvPolynomial.C
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
      s.1 s.2.1 s.2.2 I.homogenizingDegrees)

end APSCounting893.Main


