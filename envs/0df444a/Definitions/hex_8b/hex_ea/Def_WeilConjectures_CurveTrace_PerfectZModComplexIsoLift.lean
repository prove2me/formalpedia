-- Prove2me | Definitions.hex_8b.hex_ea.Def_WeilConjectures_CurveTrace_PerfectZModComplexIsoLift
-- name    : WeilConjectures_CurveTrace_PerfectZModComplexIsoLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:45.483942+00:00
-- url     : https://prove2.me/theorems/8bea183e-ac7a-5454-89d9-835096bc1e88
-- title:
--   Lifting isomorphisms of complexes of Λ-modules from abelian groups
-- statement:
--   An isomorphism of complexes of abelian groups between the underlying complexes of two complexes of $\Lambda$-modules, given by a $\Lambda$-linear map of complexes, lifts to an isomorphism of complexes of $\Lambda$-modules (`zmodComplexIsoLift`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.ZMod
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting isomorphisms of complexes of Λ-modules from abelian groups -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex
namespace WeilConjectures.CurveTrace
variable (n : ℕ) {I : Type*} {c : ComplexShape I}
  {C D : HomologicalComplex (ModuleCat.{1} (ZMod n)) c}
  (e : ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj C ≅
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj D)

def zmodComplexIsoLift : C ≅ D where
  hom := zmodComplexMapLift n e.hom
  inv := zmodComplexMapLift n e.inv
  hom_inv_id := by
    apply ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).map_injective
    simp only [Functor.map_comp, zmodComplexMapLift_forget, Functor.map_id]
    exact e.hom_inv_id
  inv_hom_id := by
    apply ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).map_injective
    simp only [Functor.map_comp, zmodComplexMapLift_forget, Functor.map_id]
    exact e.inv_hom_id

end WeilConjectures.CurveTrace


