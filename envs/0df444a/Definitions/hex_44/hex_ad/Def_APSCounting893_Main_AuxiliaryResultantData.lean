-- Prove2me | Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
-- name    : APSCounting893_Main_AuxiliaryResultantData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T04:18:18.773934+00:00
-- url     : https://prove2.me/theorems/44ad81b8-84a1-5000-97ff-4950bfbf2646
-- title:
--   Auxiliary equations and the actual sampled resultant over a coefficient ring
-- statement:
--   For a polynomial map $F=(f_0,\ldots,f_n)$ over a commutative ring, form the graph and affine-line equations
--   $$y_i-f_i(x),\qquad y_j-c_jy_n-\alpha_jt.$$
--   Homogenize all $x$ and $y$ coordinates with the prescribed degrees $d_i$, and perturb the resulting forms by $\epsilon Z_i^{d_i}$. The additional quadratic form is
--   $$H=T Z_0^2-Z_0\sum_j\lambda_jY_j+\sum_{i=1}^Nw^iZ_i^2.$$
--   The auxiliary polynomial is the actual normalized homogeneous resultant
--   $$R=\operatorname{Res}(\widehat G_1,\ldots,\widehat G_N,H).$$
--   The four parameter labels, in order, are $\epsilon,w,t,T$. These definitions work over any commutative coefficient ring.
--
--   For a reduced rational circuit and an integer sample tuple, the same construction over the rationals defines its rational sampled resultant. The sample tuple is split into the projection, direction and separating-form coordinates exactly as in the mission's existing sampled resultant. Its coefficient representation is the ordinary numerator and positive denominator of the rational coefficient. This provides the ring-level objects used to connect rational coefficient computations to the original complex sampled resultant.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1) and (4.4), printed pp. 16, 20; Equations (5.2)–(5.3), printed p. 21; Section 6.2, sampled projection, line and separating-form parameters. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The ring-level version is the same polynomial construction before mapping rational coefficients into the complex numbers.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def auxiliaryEquation {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) : MvPolynomial (Fin (n+(n+1))) (MvPolynomial (Fin 4) K) :=
  Fin.addCases
    (fun j => MvPolynomial.X (j.natAdd n) -
      MvPolynomial.rename (fun i : Fin n => i.castAdd (n+1)) (MvPolynomial.map MvPolynomial.C (F j)))
    (fun j => MvPolynomial.X (j.castSucc.natAdd n) -
      MvPolynomial.C (MvPolynomial.C (c j)) * MvPolynomial.X ((Fin.last n).natAdd n) -
      MvPolynomial.C (MvPolynomial.C (alpha j) * MvPolynomial.X 2)) (Fin.cast (Nat.add_comm _ _) i)


noncomputable def auxiliaryHForm {K : Type} [CommRing K] {n : ℕ} (lambda : Fin (n+1) → K) :
    MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K) :=
  MvPolynomial.C (MvPolynomial.X 3) * MvPolynomial.X 0 ^ 2 -
    MvPolynomial.X 0 * (∑ j : Fin (n+1),
      MvPolynomial.C (MvPolynomial.C (lambda j)) * MvPolynomial.X (j.natAdd n).succ) +
    ∑ j : Fin (n+(n+1)),
      MvPolynomial.C (MvPolynomial.X 1 ^ (j.val+1)) * MvPolynomial.X j.succ ^ 2


noncomputable def auxiliaryPerturbedEquation {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K) :=
  homogenizeAll (degrees i) (auxiliaryEquation F c alpha i) +
    MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.X i.succ ^ degrees i


noncomputable def auxiliaryResultant {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) : MvPolynomial (Fin 4) K :=
  homogeneousResultant (Fin.lastCases 2 degrees)
    (Fin.lastCases (auxiliaryHForm lambda) (auxiliaryPerturbedEquation F c alpha degrees))


noncomputable def rationalSampleCoordinates (I : ReducedCircuit) (theta : SampleTuple I) :
    (Fin I.n → ℚ) × (Fin I.n → ℚ) × (Fin (I.n+1) → ℚ) :=
  let all : Fin (I.n+I.n+(I.n+1)) → ℚ := fun i => (theta i : ℚ)
  (fun i => all ((i.castAdd I.n).castAdd (I.n+1)),
   fun i => all ((i.natAdd I.n).castAdd (I.n+1)),
   fun i => all (i.natAdd (I.n+I.n)))


noncomputable def rationalSampledResultant (I : ReducedCircuit) (theta : SampleTuple I) :
    MvPolynomial (Fin 4) ℚ :=
  let s:=rationalSampleCoordinates I theta
  auxiliaryResultant (fun j => circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))
    s.1 s.2.1 s.2.2 I.homogenizingDegrees


noncomputable def rationalSampledRepresentation (I : ReducedCircuit) (theta : SampleTuple I)
    (e : Fin 4 →₀ ℕ) : ℤ × ℕ :=
  let q:=(rationalSampledResultant I theta).coeff e
  (q.num,q.den)

end APSCounting893.Main


