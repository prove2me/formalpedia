-- Prove2me | Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
-- name    : WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:37:39.528367+00:00
-- url     : https://prove2.me/theorems/2330f42e-3cdc-5cbb-86dd-3ccf3764941e
-- title:
--   Endomorphisms of compactly supported cohomology from coefficient actions
-- statement:
--   For a cartesian square of automorphisms over an open $j$: `nativeCompactSectionsPullbackIso`: $R\Gamma_c\cong R\Gamma_c\circ p^{*}$; `compactActionFromCoefficient`: an isomorphism $p^{*}K\cong K$ induces an endomorphism of $R\Gamma_c(K)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Endomorphisms of compactly supported cohomology from coefficient actions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CompactFrobenius
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  (f : End X) [IsIso f] (p : End U) [IsIso p] (H : IsPullback p j j f)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Compactly supported cohomology invariant under pullback by an automorphism. -/
def nativeCompactSectionsPullbackIso : nativeDerivedCompactSections j n ≅
    exactDerivedPlusFunctor (coefficientPullback n p) ⋙ nativeDerivedCompactSections j n :=
  Functor.isoWhiskerLeft (nativeDerivedShriekPlus j n) (nativeDerivedSectionsPullbackIso n f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (nativeShriekPullbackPlusIso n j f p j H)
      (nativeDerivedGlobalSections X n) ≪≫
    Functor.associator _ _ _

/-- The endomorphism of compactly supported cohomology induced by an action. -/
def compactActionFromCoefficient (K : DerivedCategory.Plus (Sheaves U n))
    (a : (exactDerivedPlusFunctor (coefficientPullback n p)).obj K ≅ K) :
    End ((nativeDerivedCompactSections j n).obj K) :=
  (nativeCompactSectionsPullbackIso n j f p H).hom.app K ≫
    (nativeDerivedCompactSections j n).map a.hom

end WeilConjectures.CurveTrace.CompactFrobenius


