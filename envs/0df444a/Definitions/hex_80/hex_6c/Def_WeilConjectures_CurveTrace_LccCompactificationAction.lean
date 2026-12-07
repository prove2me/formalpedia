-- Prove2me | Definitions.hex_80.hex_6c.Def_WeilConjectures_CurveTrace_LccCompactificationAction
-- name    : WeilConjectures_CurveTrace_LccCompactificationAction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:27.881825+00:00
-- url     : https://prove2.me/theorems/806c8d5d-a115-5741-b548-20576fcb16bf
-- title:
--   A chosen extension to a smooth proper curve of a semilinear automorphism of an open part
-- statement:
--   Let $K$ be a field, $c\colon C\to\operatorname{Spec}K$ a proper morphism, smooth of relative dimension $1$, with $C$ integral, and $j\colon U\to C$ an open immersion with $U$ integral. Let $\beta$ be an automorphism of $\operatorname{Spec}K$ and $a$ an automorphism of $U$ lying over $\beta$, that is $a\,;j\,;c=j\,;c\,;\beta$.
--
--   - `CurveExtension.compactifiedSemilinearAut`: a chosen automorphism $b$ of $C$ extending $a$, obtained from the existence statement `exists_semilinear_iso` of the bundle on semilinear compactification.
--   - `CurveExtension.compactifiedSemilinearAut_open`: $j\,;b=a\,;j$.
--
--   The file does not restate that $b$ lies over $\beta$, although the existence statement provides it.
--
--   **Formalization Note.** Schemes and $K$ are in universe $0$. The automorphism is chosen by `Exists.choose`; it is in fact unique by the uniqueness statement of the same bundle.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_4d.hex_04.Def_WeilConjectures_CurveTrace_LccCompactificationSemilinear
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {U C : Scheme.{0}} [IsIntegral U] [IsIntegral C]
  (c : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ C) [IsOpenImmersion j]

def _root_.WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut (β : Aut (Spec (.of K))) (a : Aut U)
    (ha : a.hom ≫ j ≫ c = j ≫ c ≫ β.hom) : Aut C :=
  (WeilConjectures.CurveTrace.CurveExtension.exists_semilinear_iso c j β a ha).choose

theorem _root_.WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut_open (β : Aut (Spec (.of K))) (a : Aut U)
    (ha : a.hom ≫ j ≫ c = j ≫ c ≫ β.hom) :
    j ≫ (WeilConjectures.CurveTrace.CurveExtension.compactifiedSemilinearAut c j β a ha).hom = a.hom ≫ j :=
  (WeilConjectures.CurveTrace.CurveExtension.exists_semilinear_iso c j β a ha).choose_spec.2

end WeilConjectures.CurveTrace.CurveExtension

end


