-- Prove2me | Definitions.hex_2f.hex_b8.Def_WeilConjectures_P1Proper_TorsorClassRestr
-- name    : WeilConjectures_P1Proper_TorsorClassRestr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:49.936696+00:00
-- url     : https://prove2.me/theorems/2fb8947d-c2c6-5781-bbef-24d6a54e83ca
-- title:
--   Restriction of the locally constant sheaf to an étale object
-- statement:
--   For $j:Z\to X$ étale, `restrLC`: $j^*\underline M_X\cong\underline M_Z$; restriction preserves finite limits and colimits (instances); `topToU U`: the canonical map from the final object of $U_{\text{ét}}$, viewed in $X_{\text{ét}}$, to $U$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d0.Def_WeilConjectures_P1Proper_TorsorClassAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction of the locally constant sheaf to an étale object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}} {Z : Scheme.{u}} (j : Z ⟶ X) [AlgebraicGeometry.Etale j]

/-- The restriction of `LC(M)` along an étale morphism is `LC(M)`. -/
def restrLC : (restr j).obj (LCM X M) ≅ LCM Z M where
  hom := ObjectProperty.homMk
    { app W := AddCommGrpCat.ofHom (AddMonoidHom.id (LocallyConstant W.unop.left M))
      naturality _ _ _ := rfl }
  inv := ObjectProperty.homMk
    { app W := AddCommGrpCat.ofHom (AddMonoidHom.id (LocallyConstant W.unop.left M))
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Restriction preserves finite limits. Registered as an instance. -/
instance instPreservesFiniteLimitsSmallEtaleAbelianSheafRestr : PreservesFiniteLimits (restr j) := by
  have := (shriekAdj j).rightAdjoint_preservesLimits
  infer_instance

/-- Restriction preserves finite colimits. Registered as an instance. -/
instance instPreservesFiniteColimitsSmallEtaleAbelianSheafRestr : PreservesFiniteColimits (restr j) := by
  have := (restrAdj j).leftAdjoint_preservesColimits
  infer_instance

/-- The map from the image of the final object of `U_ét` to `U`. -/
def topToU (U : X.Etale) : (etaleMap U.hom).obj (topEtale U.left) ⟶ U :=
  MorphismProperty.Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ U.hom = 𝟙 _ ≫ U.hom
    rfl) trivial

variable [Finite M]

end WeilConjectures.P1Proper.TorsorClass


