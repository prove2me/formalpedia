-- Prove2me | Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift
-- name    : WeilConjectures_CurveTrace_PerfectZModComplexMapLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:08.879273+00:00
-- url     : https://prove2.me/theorems/c640d061-1171-5c8b-885d-faac9ff4a973
-- title:
--   Additive chain maps between complexes of Z/n-modules are Z/n-linear
-- statement:
--   For $n\in\mathbb N$ and complexes $C,D$ of $\mathbb Z/n$-modules, every chain map $a$ between the underlying complexes of abelian groups is $\mathbb Z/n$-linear in each degree: `zmodComplexMapLift n a` is the corresponding chain map of $\mathbb Z/n$-module complexes, whose underlying additive map is $a$; it is a quasi-isomorphism when $a$ is (instance `zmodComplexMapLift_quasiIso`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.ZMod

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Additive chain maps between complexes of Z/n-modules are Z/n-linear -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) {I : Type*} {c : ComplexShape I}
  {C D : HomologicalComplex (ModuleCat.{1} (ZMod n)) c}
  (a : ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj C ⟶
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).obj D)

/-- An additive chain map between complexes of `ℤ/n`-modules, as a `ℤ/n`-linear chain map. -/
def zmodComplexMapLift : C ⟶ D where
  f q := by
    let b : C.X q →+ D.X q := (a.f q).hom
    exact ModuleCat.ofHom (b.toZModLinearMap n)
  comm' q r _ := by
    ext x
    exact ConcreteCategory.congr_hom (a.comm q r) x

theorem zmodComplexMapLift_forget :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex c).map
      (zmodComplexMapLift n a) = a := by
  ext q x
  rfl

/-- The lift of a quasi-isomorphism is a quasi-isomorphism. -/
instance zmodComplexMapLift_quasiIso [QuasiIso a] : QuasiIso (zmodComplexMapLift n a) := by
  apply (quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1})).1
  rw [zmodComplexMapLift_forget]
  infer_instance

end WeilConjectures.CurveTrace


