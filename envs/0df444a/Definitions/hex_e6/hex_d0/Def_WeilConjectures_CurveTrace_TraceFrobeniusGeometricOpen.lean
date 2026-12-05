-- Prove2me | Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
-- name    : WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:38:20.893399+00:00
-- url     : https://prove2.me/theorems/e6d037c9-6109-5b54-99aa-ac2428b5a848
-- title:
--   The geometric open piece and its Frobenius
-- statement:
--   For $c:X\to\operatorname{Spec}\kappa$ over a finite field and an open immersion $j:U\to X$, $U_{\bar\kappa}=U\times_X X_{\bar\kappa}$ is the geometric open piece, with inclusion into $X_{\bar\kappa}$ and projection to $U$: `compactGeometricOpen`, `compactGeometricInclusion`, `compactGeometricProjection`. `compactGeometricFrobenius`: the automorphism induced by the inverse of the arithmetic Frobenius, over $U$ and forming a cartesian square; `compactCoefficientFrobeniusPlusIso`, `nativeOriginalCompactFrobenius`: the induced endomorphism of $R\Gamma_c(U_{\bar\kappa},K)$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 3.4 (tag 03SQ): the geometric Frobenius $\pi_X$ and its base change to $X_{\bar k}$, p. 3. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_35.Def_WeilConjectures_CurveTrace_TraceDerivedDescent
import Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The geometric open piece and its Frobenius -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j]

/-- The base change of an open to the algebraic closure. -/
abbrev compactGeometricOpen : Scheme.{0} := pullback j (pullback.fst c (toBase k))
/-- Its inclusion into the geometric scheme. -/
abbrev compactGeometricInclusion : compactGeometricOpen c j ⟶ geom c :=
  pullback.snd j (pullback.fst c (toBase k))
/-- Its projection to the open. -/
abbrev compactGeometricProjection : compactGeometricOpen c j ⟶ U :=
  pullback.fst j (pullback.fst c (toBase k))

/-- The Frobenius automorphism of the geometric open piece. -/
def compactGeometricFrobenius : Aut (compactGeometricOpen c j) :=
  asIso (pullback.map j (pullback.fst c (toBase k)) j (pullback.fst c (toBase k))
    (𝟙 U) (inv (tauSigma p c)) (𝟙 X) (by simp)
    (by simpa only [Category.comp_id] using (inverseTau_comp_projection p c).symm))

theorem compactGeometricFrobenius_projection :
    (compactGeometricFrobenius p c j).hom ≫ compactGeometricProjection c j =
      compactGeometricProjection c j := by
  simp only [compactGeometricFrobenius, asIso_hom, pullback.map,
    pullback.lift_fst, Category.comp_id]

theorem compactGeometricFrobenius_square :
    (compactGeometricFrobenius p c j).hom ≫ compactGeometricInclusion c j =
      compactGeometricInclusion c j ≫ inv (tauSigma p c) := by
  simp only [compactGeometricFrobenius, asIso_hom, pullback.map, pullback.lift_snd]

theorem compactGeometricFrobenius_cartesian :
    IsPullback (compactGeometricFrobenius p c j).hom (compactGeometricInclusion c j)
      (compactGeometricInclusion c j) (inv (tauSigma p c)) :=
  IsPullback.of_horiz_isIso ⟨compactGeometricFrobenius_square p c j⟩

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Pulling back along the projection then Frobenius is pulling back along the projection. -/
def compactCoefficientFrobeniusPlusIso :
    exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j)) ⋙
      exactDerivedPlusFunctor (coefficientPullback n (compactGeometricFrobenius p c j).hom) ≅
    exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j)) :=
  NatIso.ofComponents
    (fun K => DerivedCategory.Plus.ι.preimageIso
      ((derivedDescentIso n (compactGeometricProjection c j)
        (compactGeometricFrobenius p c j).hom (compactGeometricFrobenius_projection p c j)).app K.obj))
    (by
      intro K L u
      apply DerivedCategory.Plus.ι.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.app_hom]
      exact (derivedDescentIso n (compactGeometricProjection c j)
        (compactGeometricFrobenius p c j).hom
          (compactGeometricFrobenius_projection p c j)).hom.naturality u.hom)

/-- The Frobenius endomorphism of compactly supported cohomology. -/
def nativeOriginalCompactFrobenius (K : DerivedCategory.Plus (Sheaves U n)) :
    End ((nativeDerivedCompactSections (compactGeometricInclusion c j) n).obj
      ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj K)) :=
  compactActionFromCoefficient n (compactGeometricInclusion c j) (inv (tauSigma p c))
    (compactGeometricFrobenius p c j).hom (compactGeometricFrobenius_cartesian p c j) _
      ((compactCoefficientFrobeniusPlusIso n p c j).app K)

variable [IsNoetherian U] [NeZero n]
  (K : DerivedCategory (Sheaves U n)) (bound a b : ℤ) [K.IsLE bound] (hab : a ≤ b)
  (hc : ∀ q, IsConstructibleTorsion ((forgetFunctor U n).obj
    ((DerivedCategory.homologyFunctor (Sheaves U n) q).obj K)))
  (ht : ResolutionChart.DerivedStalkHasTorAmplitude K bound a b)

end WeilConjectures.CurveTrace.CompactFrobenius


