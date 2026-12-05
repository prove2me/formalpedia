-- Prove2me | Definitions.hex_ee.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeQuotient
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeQuotient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:13.004188+00:00
-- url     : https://prove2.me/theorems/eef854aa-fa78-5a5f-835d-737304b7ee6d
-- title:
--   The Godement quotient under an isomorphism
-- statement:
--   `quotientBaseChangeMap f F`, `quotientBaseChange f`: the comparison of the cokernel of the Godement unit along an isomorphism, compatible with the projection.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_cb.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeFunctor
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement quotient under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- The comparison of Godement quotients for one sheaf. -/
def quotientBaseChangeMap (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).obj ((quotient Y).obj F) ⟶
      (quotient X).obj ((smallEtalePullback f).obj F) :=
  (PreservesCokernel.iso (smallEtalePullback f) ((unit Y).app F)).hom ≫
    cokernel.map ((smallEtalePullback f).map ((unit Y).app F))
      ((unit X).app ((smallEtalePullback f).obj F)) (𝟙 _) ((stepBaseChange f).app F)
      (by simpa only [Category.id_comp] using stepBaseChange_unit f F)

@[reassoc]
theorem quotientBaseChange_projection (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map ((quotientProjection Y).app F) ≫ quotientBaseChangeMap f F =
      (stepBaseChange f).app F ≫
        (quotientProjection X).app ((smallEtalePullback f).obj F) := by
  simp only [quotientBaseChangeMap, quotientProjection, Category.assoc,
    PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

/-- The comparison of Godement quotients as a natural transformation. -/
def quotientBaseChange : quotient Y ⋙ smallEtalePullback f ⟶
    smallEtalePullback f ⋙ quotient X where
  app := quotientBaseChangeMap f
  naturality F H a := by
    letI : Epi ((quotientProjection Y).app F) :=
      inferInstanceAs (Epi (cokernel.π ((unit Y).app F)))
    letI : (smallEtalePullback f).PreservesEpimorphisms :=
      CategoryTheory.Functor.preservesEpimorphisms_of_adjunction
        (smallEtalePullbackPushforwardAdjunction f)
    apply (cancel_epi ((smallEtalePullback f).map ((quotientProjection Y).app F))).1
    simp only [Functor.comp_map, ← Category.assoc]
    have hs : (smallEtalePullback f).map ((step Y).map a) ≫ (stepBaseChange f).app H =
        (stepBaseChange f).app F ≫ (step X).map ((smallEtalePullback f).map a) :=
      (stepBaseChange f).naturality a
    rw [← Functor.map_comp, ← (quotientProjection Y).naturality,
      Functor.map_comp, Category.assoc, quotientBaseChange_projection,
      ← Category.assoc, hs, Category.assoc,
      (quotientProjection X).naturality, ← Category.assoc, ← quotientBaseChange_projection]

end WeilConjectures.CurveTrace.Godement


