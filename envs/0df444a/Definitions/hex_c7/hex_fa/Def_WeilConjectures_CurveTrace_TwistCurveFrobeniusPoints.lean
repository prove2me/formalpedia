-- Prove2me | Definitions.hex_c7.hex_fa.Def_WeilConjectures_CurveTrace_TwistCurveFrobeniusPoints
-- name    : WeilConjectures_CurveTrace_TwistCurveFrobeniusPoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:41.81992+00:00
-- url     : https://prove2.me/theorems/c7fa3e98-84d7-5068-b18d-428f6ec38928
-- title:
--   Fixed points of a Frobenius-semilinear automorphism of a smooth proper curve over an algebraically closed field, as fixed places of its function field
-- statement:
--   Let $K$ be an algebraically closed field of characteristic $p$, $c\colon Y\to\operatorname{Spec}K$ proper and smooth of relative dimension $1$ with $Y$ integral, $e$ a natural number, and $\theta$ an automorphism of $Y$ lying over the automorphism of $\operatorname{Spec}K$ induced by the inverse of the $p^e$-power Frobenius of $K$. Then $\theta$ permutes the $K$-points of $Y$, and induces on the function field $K(Y)$ the $K$-algebra endomorphism `frobAlg` $x\mapsto\psi(x)^{p^e}$, where $\psi$ is the automorphism of $K(Y)$ induced by $\theta$. The $K$-points of $Y$ correspond bijectively to the places of $K(Y)/K$ (`curvePointPlaceEquiv`).
--
--   - `Twist.curvePointPlaceEquiv_frobAlg`: under this bijection, the permutation of $K$-points induced by $\theta$ corresponds to restriction of places along `frobAlg`.
--   - `Twist.curveFrobeniusFixedPointEquiv`: the resulting bijection between the $K$-points of $Y$ fixed by the permutation and the places fixed by restriction along `frobAlg`.
--
--   **Formalization Note.** Schemes and $K$ are in universe $0$; the function field is assumed of characteristic $p$ through an instance. $K(Y)$ is a $K$-algebra through `Etale.ffAlg c`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_eb.hex_c2.Def_WeilConjectures_CurveTrace_TwistCurvePointPermutation
import Definitions.hex_88.hex_af.Def_WeilConjectures_Curve_FrobPushforward
import Definitions.hex_e5.hex_4a.Def_WeilConjectures_Curve_PlaceTransport
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme.{0}} [IsIntegral Y]
  (c : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (p : ℕ) [Fact p.Prime] [CharP K p] [CharP Y.functionField p] (e : ℕ)
  (θ : Aut Y)
  (hθc : θ.hom ≫ c = c ≫ Spec.map (CommRingCat.ofHom
    (iterateFrobeniusEquiv K p e).symm.toRingHom))

include hθc in
theorem _root_.WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv_frobAlg (x : WeilConjectures.Etale.FibPt c (𝟙 (Spec (.of K)))) :
    letI := WeilConjectures.Etale.ffAlg c
    WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c
      (WeilConjectures.CurveTrace.finitePointPermutation c θ (WeilConjectures.CurveTrace.Twist.curveSemilinearBaseIso (iterateFrobeniusEquiv K p e).symm) hθc x) =
      Place.restrictAlong
        (WeilConjectures.Curve.frobAlg p e (WeilConjectures.Etale.psiFF θ.hom)
          (WeilConjectures.Etale.psiFF_base θ.hom c c (iterateFrobeniusEquiv K p e).symm hθc))
        (WeilConjectures.Curve.isIntegral_frobAlg p e _ _) (WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c x) := by
  letI := WeilConjectures.Etale.ffAlg c
  rw [WeilConjectures.Curve.restrictAlong_frobAlg]
  apply (WeilConjectures.Curve.placeEquivT (iterateFrobeniusEquiv K p e).symm (WeilConjectures.Etale.psiFF θ.hom)
    (WeilConjectures.Etale.psiFF_base θ.hom c c (iterateFrobeniusEquiv K p e).symm hθc)).injective
  rw [Equiv.apply_symm_apply]
  exact WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv_permutation c θ (iterateFrobeniusEquiv K p e).symm hθc x


def _root_.WeilConjectures.CurveTrace.Twist.curveFrobeniusFixedPointEquiv :
    letI := WeilConjectures.Etale.ffAlg c
    Function.fixedPoints
      (WeilConjectures.CurveTrace.finitePointPermutation c θ (WeilConjectures.CurveTrace.Twist.curveSemilinearBaseIso (iterateFrobeniusEquiv K p e).symm) hθc) ≃
    Function.fixedPoints (Place.restrictAlong
      (WeilConjectures.Curve.frobAlg p e (WeilConjectures.Etale.psiFF θ.hom)
        (WeilConjectures.Etale.psiFF_base θ.hom c c (iterateFrobeniusEquiv K p e).symm hθc))
      (WeilConjectures.Curve.isIntegral_frobAlg p e _ _)) := by
  letI := WeilConjectures.Etale.ffAlg c
  refine { toFun := fun x => ⟨WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c x.val, ?_⟩
           invFun := fun v => ⟨(WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c).symm v.val, ?_⟩
           left_inv := fun x => Subtype.ext ((WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c).symm_apply_apply x.val)
           right_inv := fun v => Subtype.ext ((WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c).apply_symm_apply v.val) }
  · change Place.restrictAlong _ _ (WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c x.val) = WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c x.val
    rw [← WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv_frobAlg c p e θ hθc, x.property]
  · change _ = _
    apply (WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv c).injective
    rw [WeilConjectures.CurveTrace.Twist.curvePointPlaceEquiv_frobAlg c p e θ hθc, Equiv.apply_symm_apply]
    exact v.property

end WeilConjectures.CurveTrace.Twist

end


