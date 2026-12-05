-- Prove2me | Definitions.hex_9e.hex_c0.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
-- name    : WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTraceHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:12:12.742953+00:00
-- url     : https://prove2.me/theorems/9ec05f47-cba7-54ff-b545-e3862ee5f1b9
-- title:
--   The trace $H^2_c(X,\mu_n)\to\mathbb Z/n$ of a possibly non-reduced curve
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion, $p:P\to\operatorname{Spec}k$ and $n$ invertible in $k$.\n\n* For normalized components $N$, `componentDegree N n hn i` is $H^2(P_{\mathrm{red}},\mu_n)\to H^2(C_i,\mu_n)\cong\mathbb Z/n$ (pullback to the normalization of the $i$-th component, then the degree isomorphism of a proper smooth curve).\n* A `Construction j p n hn` consists of: finitely many components with finite generic lengths, the identification $X_{\mathrm{red}}\cong X\times_PP_{\mathrm{red}}$, normalized components, and the bijectivity of the restriction to $P_{\mathrm{red}}$, of the forget-support map, of the multidegree, and of the coefficient extensions.\n* `coordinates D` is the resulting isomorphism $H^2_c(X,\mu_n)\cong(\mathbb Z/n)^{\{\text{components}\}}$; `trace D` is $\sum_Zm_Z\,a_Z$ of the coordinates, $m_Z$ the generic multiplicity; `coefficientTrace D F` is the induced trace $H^2_c(X,F\otimes\mu_n)\to F$ for $F$ killed by $n$.\n\nFor an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
--
--   **Formalization Note.** This bundle holds only the trace and its coordinates; the structures it uses are in the bundle of normalized components; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.3 (1.1.3.1–1.1.3.4), p. 306; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. IX, Corollary 4.7, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace $H^2_c(X,\mu_n)\to\mathbb Z/n$ of a possibly non-reduced curve -/

set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
namespace WeilConjectures.CurveTrace.Nonreduced

/-- The degree on the `i`-th component: pullback of `H²(P_red, μ_n)` to the normalization of the component, followed by the degree isomorphism `H²(C, μ_n) ≃ ZMod n` of a proper smooth curve. -/
def componentDegree {k : Type} [hk : Field k] [hAlg : IsAlgClosed k]
    {X P : Scheme.{0}} {j : X ⟶ P} {p : P ⟶ Spec (.of k)}
    (N : NormalizedComponents j p) (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0)
    (i : irreducibleComponents X) :
    (WeilConjectures.Etale.mu (reduction P) n).H 2 →+ ZMod n := by
  letI hIntegral : IsIntegral (N.curve i) := N.integral i
  letI hProper : IsProper (N.map i ≫ reductionInclusion P ≫ p) := N.proper i
  letI hSmooth : SmoothOfRelativeDimension 1 (N.map i ≫ reductionInclusion P ≫ p) := N.smooth i
  exact (WeilConjectures.HigherDirectImage.Curve.H2muEquivZMod
    (N.map i ≫ reductionInclusion P ≫ p) n hn).toAddMonoidHom.comp
      (pullbackCoeff (N.map i) (betaMu (N.map i) n) 2)

/-- The data defining the trace of a possibly non-reduced curve: finitely many components of finite generic length, the identification of the reduction, normalized components, and the bijectivity of the restriction, forget-support, multidegree and coefficient-extension maps. -/
structure Construction {k : Type} [hk : Field k] [hAlg : IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [hOpen : IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) (n : ℕ) [hnz : NeZero n] (hn : (n : k) ≠ 0) where
  componentsFinite : Fintype (irreducibleComponents X)
  lengthFinite (i : irreducibleComponents X) :
    Module.length (X.presheaf.stalk i.property.1.genericPoint)
      (X.presheaf.stalk i.property.1.genericPoint) ≠ ⊤
  reductionIdentification : ∃ e : reduction X ≅ reducedOpen j,
    e.hom ≫ reducedSourceMap j = reductionInclusion X
  normalized : NormalizedComponents j p
  rootsIso : IsIso (muRestriction (reducedOpenMap j) n)
  restrictionBijective : Function.Bijective (reductionRestriction j n)
  completionBijective :
    letI hRoots : IsIso (muRestriction (reducedOpenMap j) n) := rootsIso
    Function.Bijective (forgetSupport (reducedOpenMap j) n)
  degreeBijective : Function.Bijective (AddMonoidHom.pi
    (fun i => componentDegree normalized n hn i))
  coefficientBijective (F : Type 1) [hF : AddCommGroup F]
      (hKilled : ∀ a : F, n • a = 0) :
    Function.Bijective (coefficientExtension j n F)

variable {k : Type} [hk : Field k] [hAlg : IsAlgClosed k]
  {X P : Scheme.{0}} {j : X ⟶ P} [hOpen : IsOpenImmersion j]
  {p : P ⟶ Spec (.of k)} {n : ℕ} [hnz : NeZero n] {hn : (n : k) ≠ 0}

/-- The isomorphism `H²_c(X, μ_n) ≃+ (components → ZMod n)` given by restriction to the reduction, forgetting the support, and the multidegree. -/
def coordinates (D : Construction j p n hn) : HcTwo j n ≃+ (irreducibleComponents X → ZMod n) := by
  letI hRoots : IsIso (muRestriction (reducedOpenMap j) n) := D.rootsIso
  exact (AddEquiv.ofBijective (reductionRestriction j n) D.restrictionBijective).trans
    ((AddEquiv.ofBijective (forgetSupport (reducedOpenMap j) n) D.completionBijective).trans
      (AddEquiv.ofBijective (AddMonoidHom.pi (fun i => componentDegree D.normalized n hn i))
        D.degreeBijective))

/-- The trace `H²_c(X, μ_n) →+ ZMod n`: the coordinates weighted by the generic multiplicities. -/
def trace (D : Construction j p n hn) : HcTwo j n →+ ZMod n := by
  letI hFinite : Fintype (irreducibleComponents X) := D.componentsFinite
  exact (genericMultiplicitySum X n).comp (coordinates D).toAddMonoidHom

/-- The trace `H²_c(X, F ⊗ μ_n) →+ F` for `F` killed by `n`, through the coefficient extension isomorphism and contraction with `trace`. -/
def coefficientTrace (D : Construction j p n hn) (F : Type 1) [hF : AddCommGroup F]
    (hKilled : ∀ a : F, n • a = 0) :
    ((compactH j 2).obj (coefficientTwist X n F)) →+ F :=
  (tensorContraction n F hKilled (trace D)).comp
    (AddEquiv.ofBijective (coefficientExtension j n F)
      (D.coefficientBijective F hKilled)).symm.toAddMonoidHom

end WeilConjectures.CurveTrace.Nonreduced


