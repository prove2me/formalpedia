-- Prove2me | Definitions.hex_bb.hex_ce.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation
-- name    : WeilConjectures_CurveTrace_PerfectGlobalSectionsEvaluation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:38:56.452351+00:00
-- url     : https://prove2.me/theorems/bbce4bc1-fc6f-55c1-a40a-425cfe238726
-- title:
--   Global sections as sections over the final object
-- statement:
--   `globalSectionsEquiv F`, `globalSectionsIso F`: maps from $\underline{\mathbb Z}$ to $F$ are the sections of $F$ over the final étale object, naturally in $F$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections as sections over the final object -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite AddCommGrpCat
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)

/-- Maps from the constant sheaf `ℤ` as sections over the final object. -/
def globalSectionsEquiv : ToType ((CompactSupportModel.sectionsFunctor (X := X)).obj F) ≃+
    ToType (F.obj.obj (op (topEtale X))) :=
  AddEquiv.trans
    ((constantSheafAdj (smallEtaleSiteTopology X) Ab.{1} (termIsTerminal X)).homAddEquiv _ F)
    (uliftZMultiplesAddEquiv _)

/-- The same identification as an isomorphism of abelian groups. -/
def globalSectionsIso : (CompactSupportModel.sectionsFunctor (X := X)).obj F ≅
    F.obj.obj (op (topEtale X)) := (globalSectionsEquiv F).toAddCommGrpIso

variable {F} {H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)
theorem globalSectionsEquiv_naturality
    (x : ToType ((CompactSupportModel.sectionsFunctor (X := X)).obj F)) :
    globalSectionsEquiv H ((CompactSupportModel.sectionsFunctor (X := X)).map a x) =
      a.hom.app (op (topEtale X)) (globalSectionsEquiv F x) := by
  rfl

theorem globalSectionsIso_naturality :
    (CompactSupportModel.sectionsFunctor (X := X)).map a ≫ (globalSectionsIso H).hom =
      (globalSectionsIso F).hom ≫ a.hom.app (op (topEtale X)) := by
  ext x
  exact globalSectionsEquiv_naturality a x
end WeilConjectures.CurveTrace


