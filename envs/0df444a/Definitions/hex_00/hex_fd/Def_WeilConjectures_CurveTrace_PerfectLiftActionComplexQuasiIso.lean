-- Prove2me | Definitions.hex_00.hex_fd.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexQuasiIso
-- name    : WeilConjectures_CurveTrace_PerfectLiftActionComplexQuasiIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:38.024521+00:00
-- url     : https://prove2.me/theorems/00fdb994-b564-51ce-ae9a-2448857d9a5b
-- title:
--   Lifting a group action to complexes keeps the underlying map
-- statement:
--   When complexes of abelian groups with $G$-actions are viewed as complexes of $\mathbb Z/n[G]$-modules, the lifted map of complexes forgets to the original map of abelian groups (`forgetLiftComplexMap`); in particular, a quasi-isomorphism stays one.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RepresentationTheory.Intertwining
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_ac.hex_a4.Def_WeilConjectures_CurveTrace_PerfectLiftActionComplexMap
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting a group action to complexes keeps the underlying map -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace.TorsionActions

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} {c : ComplexShape I} (n : ℕ)
  {K H : HomologicalComplex Ab.{1} c}
  (hK : ∀ i, n • 𝟙 (K.X i) = 0) (hH : ∀ i, n • 𝟙 (H.X i) = 0)
  {G : Type} [Monoid G] (ρ : G →* End K) (σ : G →* End H)
  (φ : K ⟶ H) (hφ : ∀ g, φ ≫ σ g = ρ g ≫ φ)

theorem forgetLiftComplexMap :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex c).map
        (liftComplexMap n hK hH ρ σ φ hφ) ≫ (forgetLiftComplexIso n H hH σ).hom =
      (forgetLiftComplexIso n K hK ρ).hom ≫ φ := by
  ext i x
  rfl

instance liftComplexMap_quasiIso [QuasiIso φ] :
    QuasiIso (liftComplexMap n hK hH ρ σ φ hφ) := by
  let V := forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}
  apply (quasiIso_map_iff_of_preservesHomology _ V).1
  haveI : QuasiIso ((V.mapHomologicalComplex c).map
      (liftComplexMap n hK hH ρ σ φ hφ) ≫ (forgetLiftComplexIso n H hH σ).hom) := by
    rw [forgetLiftComplexMap n hK hH ρ σ φ hφ]
    infer_instance
  exact quasiIso_of_comp_right _ (forgetLiftComplexIso n H hH σ).hom

end WeilConjectures.CurveTrace.TorsionActions


