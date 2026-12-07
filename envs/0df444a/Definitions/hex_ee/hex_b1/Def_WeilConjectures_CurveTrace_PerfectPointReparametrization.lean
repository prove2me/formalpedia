-- Prove2me | Definitions.hex_ee.hex_b1.Def_WeilConjectures_CurveTrace_PerfectPointReparametrization
-- name    : WeilConjectures_CurveTrace_PerfectPointReparametrization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:37.349313+00:00
-- url     : https://prove2.me/theorems/eeb103a4-e8fa-5ee0-8629-cb97d5b5908d
-- title:
--   Reparametrizing a geometric point by an automorphism of its spectrum does not change fibres and stalks
-- statement:
--   Let $X$ be a scheme, $\Omega$ a separably closed field, $s\colon\operatorname{Spec}\Omega\to X$ a geometric point and $e$ an automorphism of $\operatorname{Spec}\Omega$. Then $e\,;s$ ($e$ followed by $s$) is another geometric point with the same image.
--
--   The file contains three abbreviations of constructions made in the bundle on extensions of étale points.
--
--   - `pointReparamEquiv`: for an étale $X$-scheme $V$, the bijection between the lifts of $s$ to $V$ and the lifts of $e\,;s$ to $V$.
--   - `pointReparamFiberIso`: the natural isomorphism between the fibre functors of the two points on étale $X$-schemes.
--   - `pointReparamSheafIso`: the natural isomorphism between the stalk functors at $s$ and at $e\,;s$ on abelian sheaves.
--
--   **Formalization Note.** Schemes and $\Omega$ are in universe $0$; stalks are abelian groups in universe $1$. The last two abbreviations carry no explicit type in the source.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (e : Spec (.of Ω) ≅ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ X)

abbrev _root_.WeilConjectures.CurveTrace.pointReparamEquiv (V : X.Etale) :
    (Scheme.pointSmallEtale s).fiber.obj V ≃
      (Scheme.pointSmallEtale (e.hom ≫ s)).fiber.obj V :=
  ((WeilConjectures.CurveTrace.EtalePointExtension.fibreIso s e.hom).app V).toEquiv

abbrev _root_.WeilConjectures.CurveTrace.pointReparamFiberIso := WeilConjectures.CurveTrace.EtalePointExtension.fibreIso s e.hom

abbrev _root_.WeilConjectures.CurveTrace.pointReparamSheafIso := WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s e.hom

end WeilConjectures.CurveTrace

end


