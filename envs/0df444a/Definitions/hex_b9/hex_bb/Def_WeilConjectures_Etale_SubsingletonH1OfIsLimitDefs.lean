-- Prove2me | Definitions.hex_b9.hex_bb.Def_WeilConjectures_Etale_SubsingletonH1OfIsLimitDefs
-- name    : WeilConjectures_Etale_SubsingletonH1OfIsLimitDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:34.549138+00:00
-- url     : https://prove2.me/theorems/b9bb4b42-807c-5425-b645-f91676613a8b
-- title:
--   Stage classes in $H^1$ of an étale $Y$-scheme
-- statement:
--   For a scheme $Y$ and an étale $Y$-scheme $W$ (with structure map $W\to Y$), the file introduces:
--
--   - `stageDiag W`: the diagonal section $W\to W\times_YW$, as a morphism in the small étale site of $W$ from the terminal object to the base change of $W$;
--   - `stageClass W M x`: for $x\in\operatorname{Ext}^1(\mathbb Z[W],M_Y)$ on the small étale site of $Y$, the class in $H^1(W,M)=\operatorname{Ext}^1(\mathbb Z_W,M_W)$ obtained by pulling back along $W\to Y$ and composing with the diagonal;
--   - `stageSec W π`: for $\pi:T\to W$, the section $T\to W\times_YT$ induced by $\pi$.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.3 (tag 09YQ), p. 75. Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 7.1 (tag 03F3), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
import Definitions.hex_1d.hex_42.Def_WeilConjectures_P1Proper_TorsorClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stage classes in $H^1$ of an étale $Y$-scheme -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The diagonal section of the base change of `W` along `W → Y`. -/
def stageDiag {Y : Scheme.{u}} (W : Y.Etale) :
    topEtale W.left ⟶ (smallEtaleBaseChange W.hom).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl)
    (pullback.lift_snd _ _ _) trivial

/-- The class in `H1 W.left M` induced by a class in `Ext¹(ℤ[W], M_Y)`. -/
def stageClass {Y : Scheme.{u}} (W : Y.Etale) (M : Ab.{u + 1})
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) W) (const Y M) 1) : H1 W.left M :=
  ((Ext.mk₀ ((freeSheafFunctor _).map (stageDiag W))).comp (pbExt W.hom 1 (const Y M) W x)
    (zero_add 1)).comp (Ext.mk₀ (constIso W.hom M).hom) (add_zero 1)

/-- The section `T → W ×_Y T` induced by a morphism `T → W`. -/
def stageSec {Y : Scheme.{u}} (W : Y.Etale) {T : Scheme.{u}} (π : T ⟶ W.left) :
    topEtale T ⟶ (smallEtaleBaseChange (π ≫ W.hom)).obj W :=
  MorphismProperty.Over.homMk (pullback.lift π (𝟙 T) (Category.id_comp _).symm)
    (pullback.lift_snd _ _ _) trivial

end WeilConjectures.Etale


