-- Prove2me | Definitions.hex_5b.hex_1f.Def_APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
-- name    : APSCounting893_Main_FieldSymbolicAuxiliaryResultantData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T01:11:33.31416+00:00
-- url     : https://prove2.me/theorems/5b1f612a-bf33-5afd-91e3-2d3277d4be16
-- title:
--   The actual symbolic auxiliary resultant over arbitrary coefficient rings
-- statement:
--   Let $K$ be a commutative coefficient ring and let $F:K^n\to K^{n+1}$ be given by actual coordinate polynomials. Introduce independent indeterminates for the shear coefficients $c$, line direction $\alpha$, and output linear form $\lambda$. This interface constructs
--   $$
--   R(\Theta,\epsilon,w,t,T)
--   =\operatorname{Res}_{X_0,\ldots,X_N}
--     \bigl(\widehat G_1,\ldots,\widehat G_N,H_{\lambda,T,w}\bigr),
--   \qquad N=2n+1,
--   $$
--   using the existing actual normalized auxiliary-resultant definition. It flattens the parameter variables first and the four auxiliary variables last.
--
--   The definitions retain arbitrary coefficient characteristic and explicit positive-degree metadata supplied by the caller. No factorization, success condition, complexity oracle, or geometric correctness hypothesis is part of the data.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, auxiliary resultant (5.2)–(5.3), printed p. 21, symbolic parameter construction of Section 6.1, printed pp. 23–24, and Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
namespace APSCounting893.Main

/-- Flatten the parameter coefficients before the four auxiliary variables. -/
noncomputable def fieldParameterAuxiliaryFlatten {K : Type} [CommRing K] (s : ℕ) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin s) K) →+* MvPolynomial (Fin (s+4)) K :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.rename (fun i : Fin s => i.castAdd 4)).toRingHom
    (fun i : Fin 4 => MvPolynomial.X (i.natAdd s))

/-- Actual independent parameter indeterminates for the shear, line, and output form. -/
noncomputable def fieldSymbolicSampleCoordinates (K : Type) [CommRing K] (n : ℕ) :
    (Fin n → MvPolynomial (Fin (n+n+(n+1))) K) ×
    (Fin n → MvPolynomial (Fin (n+n+(n+1))) K) ×
    (Fin (n+1) → MvPolynomial (Fin (n+n+(n+1))) K) :=
  (fun i => MvPolynomial.X ((i.castAdd n).castAdd (n+1)),
   fun i => MvPolynomial.X ((i.natAdd n).castAdd (n+1)),
   fun i => MvPolynomial.X (i.natAdd (n+n)))

/-- The actual normalized auxiliary resultant before any parameters are sampled. -/
noncomputable def fieldSymbolicAuxiliaryResultant {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (d : Fin (n+(n+1)) → ℕ) :
    MvPolynomial (Fin (n+n+(n+1)+4)) K :=
  let s := fieldSymbolicSampleCoordinates K n
  fieldParameterAuxiliaryFlatten (n+n+(n+1))
    (auxiliaryResultant (fun j => MvPolynomial.map MvPolynomial.C (F j))
      s.1 s.2.1 s.2.2 d)
end APSCounting893.Main


