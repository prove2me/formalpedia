-- Prove2me | Definitions.hex_cf.hex_e6.Def_WeilConjectures_CurveTrace_TwistRootShriekBaseChange
-- name    : WeilConjectures_CurveTrace_TwistRootShriekBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:25.553211+00:00
-- url     : https://prove2.me/theorems/cfe6d56d-67cb-5ad9-adb7-e22bd090cd97
-- title:
--   The base change isomorphisms for extension by zero defined through chosen fibre products agree with those of a general cartesian square
-- statement:
--   Let $j\colon U\to X$ be an étale morphism and $g\colon X'\to X$ a morphism of schemes. This project has two constructions of base change isomorphisms for extension by zero $j_!$ on abelian sheaves on small étale sites: one for the chosen fibre product $U\times_XX'$ (`Etale.shriekBaseChangeIso`, with auxiliary isomorphisms `Etale.shriekSiteIso` and `Etale.restrPushforwardIso`), and one for an arbitrary cartesian square (`shriekCartesianIso`, `shriekCartesianSiteIso`, `restrCartesianPushforwardIso`).
--
--   - `Twist.shriekSiteIso_inv_eq_cartesian`: the two isomorphisms of functors between sites agree, objectwise (one being the inverse of the other's inverse).
--   - `Twist.restrPushforwardIso_eq_cartesian`: the two isomorphisms between restriction and pushforward functors agree.
--   - `Twist.shriekBaseChangeIso_eq_cartesian`: the two base change isomorphisms $g^*j_!\cong j'_!g'^*$ agree, for the cartesian square of the chosen fibre product.
--
--   **Formalization Note.** Schemes are in universe $0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {U X X' : Scheme.{0}} (j : U ⟶ X) [Etale j] (g : X' ⟶ X)

theorem _root_.WeilConjectures.CurveTrace.Twist.shriekSiteIso_inv_eq_cartesian (W : FiniteFields.Etale.SmallEtaleSite U) :
    (WeilConjectures.Etale.shriekSiteIso j g).inv.app W =
      (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j g (pullback.fst j g) (pullback.snd j g)
        (IsPullback.of_hasPullback j g)).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp [WeilConjectures.Etale.shriekSiteIso, WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso]
  · simp [WeilConjectures.Etale.shriekSiteIso, WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso]

theorem _root_.WeilConjectures.CurveTrace.Twist.restrPushforwardIso_eq_cartesian :
    WeilConjectures.Etale.restrPushforwardIso j g = WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  apply Iso.ext
  ext G : 2
  apply Sheaf.hom_ext
  ext V : 1
  have hN : (WeilConjectures.Etale.shriekSiteIso j g).inv = (WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso j g (pullback.fst j g)
      (pullback.snd j g) (IsPullback.of_hasPullback j g)).hom :=
    NatTrans.ext (funext (WeilConjectures.CurveTrace.Twist.shriekSiteIso_inv_eq_cartesian j g))
  simp [WeilConjectures.Etale.restrPushforwardIso, WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousIso]
  rw [hN]

theorem _root_.WeilConjectures.CurveTrace.Twist.shriekBaseChangeIso_eq_cartesian :
    WeilConjectures.Etale.shriekBaseChangeIso j g = WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j g (pullback.fst j g) (pullback.snd j g)
      (IsPullback.of_hasPullback j g) := by
  unfold WeilConjectures.Etale.shriekBaseChangeIso WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso
  rw [WeilConjectures.CurveTrace.Twist.restrPushforwardIso_eq_cartesian]

end WeilConjectures.CurveTrace.Twist

end


