-- Prove2me | Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
-- name    : WeilConjectures_Etale_RestrBaseChangeIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:28:24.634398+00:00
-- url     : https://prove2.me/theorems/9581de29-0dc6-59a8-88e6-9718218f52a5
-- title:
--   Base change isomorphisms for open restriction and extension by zero, on sheaves and on $D^+$
-- statement:
--   For a cartesian square $(u,j',j,i)$ with $j$, $j'$ étale (open immersions for the extension by zero):\n* the restriction mate $u^*j^*\to j'^*i^*$ is an isomorphism (`restrCartesianMate_isIso`), giving `restrBaseChangeIso`;\n* `shriekBaseChangePlus` is $i^{*+}j_!^+\cong j'^+_!u^{*+}$ on $D^+$, induced by the base change isomorphism of $j_!$ on sheaves;\n* `restrBaseChangePlus` is $u^{*+}j^{*+}\cong j'^{*+}i^{*+}$ on $D^+$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.70.5 (tag 03S6), p. 115; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
import Definitions.hex_c1.hex_12.Def_WeilConjectures_Homological_DerivedSquareIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change isomorphisms for open restriction and extension by zero, on sheaves and on $D^+$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (pullPlus sqPullIso)
open WeilConjectures.Etale.TraceFlat (restrCartesianMate restrCartesianMate_eq_sqPullIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5fcShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

variable {U P U' P' : Scheme.{0}} {j : U ⟶ P} [Etale j] {i : P' ⟶ P} {u : U' ⟶ U}
  {j' : U' ⟶ P'} [Etale j'] (h : IsPullback u j' j i)

/-- The restriction mate of a cartesian square is an isomorphism. -/
instance restrCartesianMate_isIso : IsIso (restrCartesianMate j i u j' h) := by
  have (G : SmallEtaleAbelianSheaf P) : IsIso ((restrCartesianMate j i u j' h).app G) := by
    have e := restrCartesianMate_eq_sqPullIso j i u j' h G
    have e' : (restrCartesianMate j i u j' h).app G =
        ((smallEtalePullback u).map ((restrIsoPullback j).hom.app G) ≫
          (sqPullIso j i j' u h.w.symm).hom.app G) ≫
          (restrIsoPullback j').inv.app ((smallEtalePullback i).obj G) := by
      rw [← e]; simp
    rw [e']
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism `j^* ⋙ u^* ≅ i^* ⋙ j'^*` of a cartesian square. -/
def restrBaseChangeIso : restr j ⋙ smallEtalePullback u ≅ smallEtalePullback i ⋙ restr j' :=
  asIso (restrCartesianMate j i u j' h)

/-- The isomorphism `j_! ⋙ i^* ≅ u^* ⋙ j'_!` on `D⁺`. -/
def shriekBaseChangePlus :
    pullPlus (shriek j) ⋙ pullPlus (smallEtalePullback i) ≅
      pullPlus (smallEtalePullback u) ⋙ pullPlus (shriek j') :=
  (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (X := pullPlus (smallEtalePullback u) ⋙ pullPlus (shriek j'))
    (Y := pullPlus (shriek j) ⋙ pullPlus (smallEtalePullback i))
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (derivedSquareIso (shriekCartesianIso j i u j' h).symm))).symm

/-- The isomorphism `j^* ⋙ u^* ≅ i^* ⋙ j'^*` on `D⁺`. -/
def restrBaseChangePlus :
    pullPlus (restr j) ⋙ pullPlus (smallEtalePullback u) ≅
      pullPlus (smallEtalePullback i) ⋙ pullPlus (restr j') :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedSquareIso (restrBaseChangeIso h)))

end WeilConjectures.Etale


