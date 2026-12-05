-- Prove2me | Definitions.hex_cf.hex_1e.Def_WeilConjectures_Etale_FiniteLocalPresentation_FiniteLocalPresentationPullback
-- name    : WeilConjectures_Etale_FiniteLocalPresentation_FiniteLocalPresentationPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:03.685418+00:00
-- url     : https://prove2.me/theorems/cf1ef083-1f4b-5ab3-b05c-e4d86c1a4afa
-- title:
--   Pullback of a finite locally constant presentation
-- statement:
--   Let $F$ be an abelian sheaf on the small étale site of $X$ with a `FiniteLocallyConstantPresentation` (an étale cover of $X$ on whose members $F$ becomes constant with finite value), and $f:Y\to X$ a morphism. `baseChange P f` is a presentation of the same kind for $f^*F$, built on the pulled-back cover $\{U_j\times_XY\to Y\}$.
--
--   **Formalization Note.** The pulled-back cover, its maps to the original cover and the commutativity of the squares are `private` (`pullbackCover`, `pullbackCoverToOriginal`, `pullbackCover_condition`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.2 (tag 095B), cited in the proof of Lemma 71.5 (tag 095G), p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of a finite locally constant presentation -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

universe u

namespace WeilConjectures.Etale.FiniteLocalPresentation

/-- The étale cover of `Y` obtained by pulling back the cover of the presentation along `f`. -/
private def pullbackCover
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X) :
    Scheme.Cover.{u}
      (AlgebraicGeometry.Scheme.precoverage @AlgebraicGeometry.Etale) Y := by
  letI overBase : X.Over X := ⟨𝟙 X⟩
  letI overSource : Y.Over X := ⟨f⟩
  letI coverOverBase : P.cover.Over X := P.over
  letI mapOverBase : f.IsOver X := ⟨Category.comp_id f⟩
  exact P.cover.pullbackCoverOver X f

/-- The projection from a member of the pulled-back cover to the corresponding member of the original cover. -/
private def pullbackCoverToOriginal
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X)
    (j : (pullbackCover P f).I₀) :
    (pullbackCover P f).X j ⟶ P.cover.X j := by
  letI overBase : X.Over X := ⟨𝟙 X⟩
  letI overSource : Y.Over X := ⟨f⟩
  letI coverOverBase : P.cover.Over X := P.over
  letI mapOverBase : f.IsOver X := ⟨Category.comp_id f⟩
  exact (pullback.snd (f.asOver X) ((P.cover.f j).asOver X)).left

private lemma pullbackCover_condition
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X)
    (j : (pullbackCover P f).I₀) :
    (pullbackCover P f).f j ≫ f = pullbackCoverToOriginal P f j ≫ P.cover.f j := by
  let overBase : X.Over X := ⟨𝟙 X⟩
  let overSource : Y.Over X := ⟨f⟩
  let coverOverBase : P.cover.Over X := P.over
  let mapOverBase : f.IsOver X := ⟨Category.comp_id f⟩
  exact congrArg CategoryTheory.Over.Hom.left
    (pullback.condition (f := f.asOver X) (g := (P.cover.f j).asOver X))

/-- The finite locally constant presentation of the pullback of `F` along `f`. -/
def baseChange
    {X Y : Scheme.{u}} {F : SmallEtaleAbelianSheaf X}
    (P : FiniteLocallyConstantPresentation F) (f : Y ⟶ X) :
    FiniteLocallyConstantPresentation ((smallEtalePullback f).obj F) := by
  let cover := pullbackCover P f
  letI overBase : X.Over X := ⟨𝟙 X⟩
  letI overSource : Y.Over X := ⟨f⟩
  letI coverOverBase : P.cover.Over X := P.over
  let coverOver : cover.Over Y := by
    letI coverComponentOver (j : cover.I₀) : (cover.X j).Over Y := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact {
    cover := cover
    «over» := coverOver
    etale := by
      let coverOverSource : cover.Over Y := coverOver
      exact fun j => cover.map_prop j
    coefficient := fun j => P.coefficient j
    coefficient_finite := fun j => P.coefficient_finite j
    pullbackIso := fun j => by
      let e := ((smallEtalePullbackComp (cover.f j) f).app F).symm
      rw [pullbackCover_condition P f j] at e
      exact
        e ≪≫
          (smallEtalePullbackComp (pullbackCoverToOriginal P f j)
            (P.cover.f j)).app F ≪≫
          (smallEtalePullback (pullbackCoverToOriginal P f j)).mapIso (P.pullbackIso j) ≪≫
          (smallEtalePullbackConstantIso
            (pullbackCoverToOriginal P f j)).app (P.coefficient j) }

end WeilConjectures.Etale.FiniteLocalPresentation


