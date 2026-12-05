-- Prove2me | Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
-- name    : WeilConjectures_CurveTrace_PerfectPointGlobalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:40.063607+00:00
-- url     : https://prove2.me/theorems/8b13f7c7-ba91-547f-a8e4-7f38fab3d6cb
-- title:
--   Global sections of a pushforward and over a separably closed field
-- statement:
--   `pushforwardGlobalSectionsIso f F`: $\Gamma(Y,F)\cong\Gamma(X,f_*F)$, naturally; `sepClosedGlobalFibreIso K G`: for $K$ separably closed, $\Gamma(\operatorname{Spec}K,G)$ is the stalk of $G$ at the identity point, naturally.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.2 (tag 03QU): étale cohomology of $\operatorname{Spec}K$ is Galois cohomology of the absolute Galois group, p. 92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation
import Definitions.hex_68.hex_bd.Def_WeilConjectures_CurveTrace_PerfectSepClosedPointSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of a pushforward and over a separably closed field -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : Y ⟶ X) (F : SmallEtaleAbelianSheaf Y)

/-- Global sections of a pushforward as global sections upstairs. -/
def pushforwardGlobalSectionsIso : (CompactSupportModel.sectionsFunctor (X := Y)).obj F ≅
    (CompactSupportModel.sectionsFunctor (X := X)).obj ((smallEtalePushforward f).obj F) :=
  (preadditiveYoneda.obj F).mapIso (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).op ≪≫
    ((smallEtalePullbackPushforwardAdjunction f).homAddEquiv
      (const X (AddCommGrpCat.of (ULift.{1} ℤ))) F).toAddCommGrpIso

variable {F} {H : SmallEtaleAbelianSheaf Y} (a : F ⟶ H)
theorem pushforwardGlobalSectionsIso_naturality :
    (CompactSupportModel.sectionsFunctor (X := Y)).map a ≫ (pushforwardGlobalSectionsIso f H).hom =
      (pushforwardGlobalSectionsIso f F).hom ≫
        (CompactSupportModel.sectionsFunctor (X := X)).map ((smallEtalePushforward f).map a) := by
  ext x
  change (smallEtalePullbackPushforwardAdjunction f).homEquiv _ H
      ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫ (x ≫ a)) =
    (smallEtalePullbackPushforwardAdjunction f).homEquiv _ F
      ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫ x) ≫ (smallEtalePushforward f).map a
  rw [← Category.assoc]
  exact (smallEtalePullbackPushforwardAdjunction f).homEquiv_naturality_right _ a

variable (K : Type) [Field K] [IsSepClosed K]
  (G : SmallEtaleAbelianSheaf (Spec (.of K)))
/-- Global sections over a separably closed field as the stalk. -/
def sepClosedGlobalFibreIso : (CompactSupportModel.sectionsFunctor (X := Spec (.of K))).obj G ≅
    (PointSections.selfPoint K).sheafFiber.obj G :=
  globalSectionsIso G ≪≫ PointSections.presheafIso K G.obj

variable {G} {H' : SmallEtaleAbelianSheaf (Spec (.of K))} (b : G ⟶ H')
theorem sepClosedGlobalFibreIso_naturality :
    (CompactSupportModel.sectionsFunctor (X := Spec (.of K))).map b ≫ (sepClosedGlobalFibreIso K H').hom =
      (sepClosedGlobalFibreIso K G).hom ≫ (PointSections.selfPoint K).sheafFiber.map b := by
  simp only [sepClosedGlobalFibreIso, Iso.trans_hom]
  rw [← Category.assoc, globalSectionsIso_naturality, Category.assoc,
    PointSections.presheafIso_naturality, ← Category.assoc]
  rfl
variable [IsAlgClosed K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (T : SmallEtaleAbelianSheaf Z)

end WeilConjectures.CurveTrace


