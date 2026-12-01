-- Prove2me | Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
-- name    : APSCounting893_Main_FieldLineGeometry
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T22:58:49.843828+00:00
-- url     : https://prove2.me/theorems/bb88d2d6-1250-5770-a15c-05af0954fbf8
-- title:
--   Field-generic APS normalization and line geometry
-- statement:
--   These definitions give the line-reduction geometry over a field $K$, for use in particular over the actual algebraic closures of the allowed coefficient fields.
--
--   A reduced map is a polynomial map $F:K^n\to K^{n+1}$ with $n>0$, a degree bound $d\ge2$, and image closure $Y$ of dimension $n$. For $c\in K^n$, the prescribed linear projection and its pullback are
--   $$
--   \pi_c(y)_i=y_i-c_i y_{n+1},\qquad \beta_c=\pi_c\circ F.
--   $$
--   The normalization predicate records the actual finite morphism, surjectivity, pullback injectivity and integral coordinate equations over the coordinate rings.
--
--   A good open set $U$ is a nonempty relatively open part of $Y$ contained in the actual image of $F$, over which $F$ is finite. Put
--   $$
--   V=K^n\setminus\pi_c(Y\setminus U),\qquad L=K\alpha,\qquad
--   D=\overline{\{x:\beta_c(x)\in L\cap V\}},\qquad
--   Y_0=Y\cap\pi_c^{-1}(0).
--   $$
--   Here $D$ is the input-coordinate realization of the closed graph curve; the displayed closure is part of its definition. Line data choose $c,U,\alpha\ne0$ with $L\cap V$ nonempty.
--
--   The module also records the actual affine equations over $K[t]$ and the function-field conclusion for each component. That conclusion uses the fraction field of its actual coordinate ring and pins the parameter by $\beta_i=\alpha_i t$. Domainhood and finiteness belong to this conclusion predicate, rather than to the line-data hypotheses.
--
--   These interfaces retain actual vanishing ideals, coordinate rings, closure and dimension. They introduce no separability or characteristic bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15, Sections 4.1–4.3, Propositions 4.1, 4.2 and 4.5, equations (4.1), (4.2), and (4.4), printed pp. 15–19, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Field-generic versions of the prescribed normalization, good-open line reduction, closed graph curve and actual function-field interfaces.

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_89.hex_4c.Def_APSCounting893_Main_LineGeometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
namespace APSCounting893.Main.FieldGeometry

structure RawMap (K : Type) [Field K] where
  n : ℕ
  F : PolynomialMap K n (n+1)
  d : ℕ

structure ReducedMap (K : Type) [Field K] extends RawMap K where
  positive : 0 < n
  degree_ge_two : 2 ≤ d
  degree_bound : ∀ i, (F i).totalDegree ≤ d
  dimension : RSCapacity.algDim (imageClosure F) = ((n : ℕ∞) : WithBot ℕ∞)

instance {K : Type} [Field K] : Coe (ReducedMap K) (RawMap K) := ⟨ReducedMap.toRawMap⟩

noncomputable def normalizationPolynomials {K : Type} [Field K] {n : ℕ} (c : Affine K n) :
    PolynomialMap K (n+1) n :=
  fun i => MvPolynomial.X i.castSucc - MvPolynomial.C (c i) * MvPolynomial.X (Fin.last n)

noncomputable def normalization {K : Type} [Field K] {n : ℕ}
    (c : Affine K n) : Affine K (n+1) → Affine K n := evaluate (normalizationPolynomials c)

noncomputable def IsNormalization {K : Type} [Field K] {n : ℕ}
    (Y : Set (Affine K (n+1))) (c : Affine K n) : Prop :=
  FiniteMorphism Y (normalizationPolynomials c) ∧ normalization c '' Y = Set.univ ∧
    PullbackInjective Y Set.univ (normalizationPolynomials c) ∧
    CoordinatesIntegral Y (normalizationPolynomials c)

noncomputable def betaPolynomials {K : Type} [Field K]
    (F : ReducedMap K) (c : Affine K F.n) : PolynomialMap K F.n F.n :=
  fun j => MvPolynomial.eval₂Hom MvPolynomial.C F.F (normalizationPolynomials c j)

noncomputable def GoodOpen {K : Type} [Field K]
    (F : ReducedMap K) (U : Set (Affine K (F.n+1))) : Prop :=
  RelativeOpen (imageClosure F.F) U ∧ U.Nonempty ∧
    U ⊆ Set.range (evaluate F.F) ∧ FiniteOverOpen Set.univ F.F U

noncomputable def normalizationOpen {K : Type} [Field K]
    (F : ReducedMap K) (c : Affine K F.n)
    (U : Set (Affine K (F.n+1))) : Set (Affine K F.n) :=
  (normalization c '' (imageClosure F.F \ U))ᶜ

noncomputable def closedGraphCurve {K : Type} [Field K]
    (F : ReducedMap K) (c alpha : Affine K F.n)
    (U : Set (Affine K (F.n+1))) : Set (Affine K F.n) :=
  RSCapacity.zClosure {x | evaluate (betaPolynomials F c) x ∈
    affineLine 0 alpha ∩ normalizationOpen F c U}

noncomputable def zeroFiber {K : Type} [Field K]
    (F : ReducedMap K) (c : Affine K F.n) : Set (Affine K (F.n+1)) :=
  {y | y ∈ imageClosure F.F ∧ normalization c y = 0}

structure LineData {K : Type} [Field K] (F : ReducedMap K) where
  c : Affine K F.n
  normalization : IsNormalization (imageClosure F.F) c
  U : Set (Affine K (F.n+1))
  goodOpen : GoodOpen F U
  alpha : Affine K F.n
  nonzero : alpha ≠ 0
  meetsOpen : (affineLine 0 alpha ∩ normalizationOpen F c U).Nonempty

noncomputable def affineLineEquations {K : Type} [Field K]
    (F : RawMap K) (c alpha : Affine K F.n) :
    Fin ((F.n+1)+F.n) → MvPolynomial (Fin (F.n+(F.n+1))) (Polynomial K) :=
  Fin.addCases
    (fun j => MvPolynomial.X (j.natAdd F.n) -
      MvPolynomial.rename (fun i : Fin F.n => i.castAdd (F.n+1))
        (MvPolynomial.map Polynomial.C (F.F j)))
    (fun j => MvPolynomial.X (j.castSucc.natAdd F.n) -
      MvPolynomial.C (Polynomial.C (c j)) * MvPolynomial.X ((Fin.last F.n).natAdd F.n) -
      MvPolynomial.C (Polynomial.C (alpha j) * Polynomial.X))

noncomputable def FiniteLineFunctionField {K : Type} [Field K]
    (F : ReducedMap K) (D : LineData F) (W : Set (Affine K F.n)) : Prop :=
  ∃ h : IsDomain (CoordinateRing W),
    letI := h
    ∃ a : Algebra (RatFunc K) (FractionRing (CoordinateRing W)),
      letI := a
      IsScalarTower K (RatFunc K) (FractionRing (CoordinateRing W)) ∧
      Module.Finite (RatFunc K) (FractionRing (CoordinateRing W)) ∧
      ∀ i : Fin F.n,
        algebraMap (CoordinateRing W) (FractionRing (CoordinateRing W))
          (Ideal.Quotient.mk _ (betaPolynomials F D.c i)) =
          algebraMap K (FractionRing (CoordinateRing W)) (D.alpha i) *
            algebraMap (RatFunc K) (FractionRing (CoordinateRing W))
              (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)
end APSCounting893.Main.FieldGeometry


